import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Finset
namespace M22
noncomputable section

abbrev Label := Fin 7 × Fin 11
abbrev Point := Fin 7 → Fin 3 → ℝ
def dot (x y : Point) := ∑ i, ∑ j, x i j * y i j
def Code (X : Label → Point) : Prop :=
  Function.Injective X ∧ ∀ p, dot (X p) (X p) = 1

def CM (f : ℝ → ℝ) : Prop :=
  ∃ D : ℕ → ℝ → ℝ, D 0 = f ∧ ∀ n x, x ∈ Set.Ioc (0:ℝ) 4 →
    HasDerivWithinAt (D n) (D (n+1) x) (Set.Ioc 0 4) x ∧
    0 ≤ (-1:ℝ)^n * D n x

def jet : ℕ → ℝ → ℝ
  | 0 => fun x => (4-x)^3
  | 1 => fun x => -3*(4-x)^2
  | 2 => fun x => 6*(4-x)
  | 3 => fun _ => -6
  | _+4 => fun _ => 0

theorem cubicCM : CM (fun x => (4-x)^3) := by
  refine ⟨jet, rfl, ?_⟩
  intro n x hx
  have h := (hasDerivAt_id' x).const_sub 4
  have le := sub_nonneg.mpr hx.2
  rcases n with _|_|_|_|n
  · constructor
    · apply HasDerivAt.hasDerivWithinAt
      simpa [jet, Pi.pow_def, mul_assoc, mul_comm, mul_left_comm] using h.pow 3
    · simpa [jet] using pow_nonneg le 3
  · constructor
    · apply HasDerivAt.hasDerivWithinAt
      have a := (h.pow 2).const_mul (-3)
      norm_num [jet,Pi.pow_def] at a ⊢
      convert a using 1
      ring
    · simp [jet]; nlinarith [sq_nonneg (4-x)]
  · constructor
    · simpa [jet] using (h.const_mul 6).hasDerivWithinAt (s := Set.Ioc 0 4)
    · norm_num [jet]; linarith
  · constructor
    · exact (hasDerivAt_const x (-6:ℝ)).hasDerivWithinAt
    · norm_num [jet]
  · exact ⟨(hasDerivAt_const x (0:ℝ)).hasDerivWithinAt, by simp [jet]⟩

def energy (f : ℝ → ℝ) (X : Label → Point) :=
  ((∑ p, ∑ q, f (2 - 2*dot (X p) (X q))) - 77*f 0)/2
def Universal (X : Label → Point) : Prop :=
  ∀ f, CM f → ∀ Y, Code Y → energy f X ≤ energy f Y
def score (X : Label → Point) := ∑ p, ∑ q, (1+dot (X p) (X q))^3

theorem scoreEnergy (X : Label → Point) :
    energy (fun x => (4-x)^3) X = (8 * score X - 77*64)/2 := by
  unfold energy score
  have e (z : ℝ) : (4-(2-2*z))^3 = 8*(1+z)^3 := by ring
  simp only [e, mul_sum]
  norm_num

def raw (i : Fin 11) : ℤ × ℤ × ℤ :=
  match i.val with
  | 0 => (0,0,21)
  | 1 => (19,-4,8)
  | 2 => (6,18,9)
  | 3 => (-16,11,8)
  | 4 => (-16,-11,8)
  | 5 => (6,-18,9)
  | 6 => (14,7,-14)
  | 7 => (-4,16,-13)
  | 8 => (-16,4,-13)
  | 9 => (-4,-16,-13)
  | _ => (14,-7,-14)
def gram (i j : Fin 11) : ℤ :=
  (raw i).1*(raw j).1 + (raw i).2.1*(raw j).2.1 + (raw i).2.2*(raw j).2.2

set_option maxRecDepth 4000 in
theorem rawCheck : ∀ i j : Fin 11, gram i i = 441 ∧ (gram i j = 441 → i = j) := by
  decide +kernel

def add11 (f : Fin 11 → ℤ) :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10)))))))))
theorem sum11 (f : Fin 11 → ℤ) : ∑ i, f i = add11 f := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl
set_option maxRecDepth 4000 in
theorem blockCheck :
    (∑ i, ∑ j, (441 + gram i j)^3) = (20891376028:ℤ) := by
  simp only [sum11]
  decide +kernel

def triple (i : Fin 11) (j : Fin 3) : ℝ :=
  (if j.val = 0 then (raw i).1 else if j.val = 1 then (raw i).2.1
  else (raw i).2.2 : ℤ) / (21:ℝ)
def test (p : Label) : Point :=
  fun a j => if p.1 = a then triple p.2 j else 0

theorem testGram (a b : Fin 7) (i j : Fin 11) :
    dot (test (a,i)) (test (b,j)) = if a=b then (gram i j:ℝ)/441 else 0 := by
  have e (k : Fin 7) :
      (∑ l, test (a,i) k l * test (b,j) k l) =
      if a=k then (if a=b then (gram i j:ℝ)/441 else 0) else 0 := by
    by_cases hk : a=k
    · subst k
      by_cases hb : a=b
      · subst b
        simp [test, Fin.sum_univ_succ, triple, gram]
        ring
      · simp [test,hb,Ne.symm hb]
    · simp [test,hk]
  unfold dot
  simp only [e, sum_ite_eq, mem_univ, ite_true]

theorem testCode : Code test := by
  have unit : ∀ p, dot (test p) (test p) = 1 := by
    rintro ⟨a,i⟩
    rw [testGram, ite_eq_left rfl, (rawCheck i i).1]
    norm_num
  refine ⟨?_,unit⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  have e : dot (test (a,i)) (test (b,j)) = 1 := by rw [he, unit]
  rw [testGram] at e
  split at e
  · rename_i ab
    have z : (gram i j:ℝ) = 441 := by linarith
    have ij := (rawCheck i j).2 (by exact_mod_cast z)
    rw [ab,ij]
  · norm_num at e

theorem testScore : score test = 7*(20891376028/(441:ℝ)^3+726) := by
  have f (a b : Fin 7) (i j : Fin 11) :
      (1+dot (test (a,i)) (test (b,j)))^3 =
      1 + (if a=b then (((441 + gram i j)^3:ℤ):ℝ) * (1/441^3) - 1 else 0) := by
    rw [testGram]
    split <;> push_cast <;> ring
  have h (a : Fin 7) (i : Fin 11) :
      (∑ q, (1+dot (test (a,i)) (test q))^3) =
      77 + (((∑ j, (441 + (gram i j:ℝ))^3) : ℝ) * (1/441^3) - 11) := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [f, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    simp [sum_sub_distrib, ← sum_mul]
    ring
  unfold score
  rw [Fintype.sum_prod_type]
  have block : (∑ i, ∑ j, (441 + (gram i j:ℝ))^3) = 20891376028 := by
    exact_mod_cast blockCheck
  simp only [h]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, block]
  norm_num

structure Profile (X : Label → Point) : Prop where
  code : Code X
  counts : ∀ p, ∃ N : Finset Label, N.card = 16 ∧ p ∉ N ∧
    ∀ q, q ≠ p → dot (X p) (X q) = if q ∈ N then -3/8 else 1/12

theorem oldScore {X : Label → Point} (P : Profile X) :
    score X = 77*(8 + 16*(1-3/8)^3 + 60*(1+1/12)^3) := by
  have h (p : Label) : (∑ q, (1+dot (X p) (X q))^3)
      = 8 + 16*(1-3/8)^3 + 60*(1+1/12)^3 := by
    obtain ⟨N,c,n,e⟩ := P.counts p
    have expand (q : Label) :
        (1+dot (X p) (X q))^3 = (1+1/12)^3 +
        (if p=q then 8-(1+1/12)^3 else 0) +
        (if q ∈ N then (1-3/8)^3-(1+1/12)^3 else 0) := by
      by_cases he : q=p
      · subst q
        rw [P.code.2 p, ite_eq_left rfl, ite_eq_right n]
        ring
      · rw [e q he, ite_eq_right (Ne.symm he)]
        split <;> ring
    simp only [expand, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, c]
    norm_num [Label, Fintype.card_prod]
  unfold score
  simp only [h,sum_const,nsmul_eq_mul]
  norm_num [Label, Fintype.card_prod]

theorem defeats {C F : Type} (E : F → C → ℝ) (valid : C → Prop)
    (ok : F → Prop) {X Y : C} {f : F} (cy : valid Y) (hf : ok f)
    (h : E f Y < E f X) : valid Y ∧ E f Y < E f X ∧
    ¬ (∀ g, ok g → ∀ Z, valid Z → E g X ≤ E g Z) :=
  ⟨cy, h, fun U => (not_le.mpr h) (U f hf Y cy)⟩

theorem answer {X : Label → Point} (P : Profile X) :
    Code test ∧ energy (fun x => (4-x)^3) test < energy (fun x => (4-x)^3) X ∧
    ¬ Universal X := by
  refine defeats energy Code CM (X := X) (Y := test) (f := fun x => (4-x)^3) testCode cubicCM ?_
  rw [scoreEnergy, scoreEnergy, oldScore P, testScore]
  norm_num

#print axioms cubicCM
#print axioms rawCheck
#print axioms blockCheck
#print axioms testGram
#print axioms testCode
#print axioms testScore
#print axioms oldScore
#print axioms answer

-- Scalar implications in the separate local argument.
theorem projectionEquality (A B C D E : ℝ)
    (m : A+B+C+D+E ≤ 3240) (a : 2025 ≤ A) (b : 270 ≤ B)
    (c : 405 ≤ C) (d : 360 ≤ D) (e : 180 ≤ E) :
    A=2025 ∧ B=270 ∧ C=405 ∧ D=360 ∧ E=180 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem secondVariation (mass moment speed edge : ℝ) :
    (1-(1/12)*(-3/8))*mass+(2+1/12-3/8)*moment+
    ((1-1/12)*(1+3/8)-(22/3+55/288))*speed+
    (1+1/12)*(2*(11/3)*speed+2*moment)-(11/24)*edge =
    33/32*mass+31/8*moment+11/24*(4*(1-1/12)*speed-edge) := by ring

theorem nonedge (h : ℝ) (bound : h ≤ 24) : h^3 ≤ 24*h^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg h)]

theorem edgeTerm (w t : ℝ) :
    (4*w)^3 - 6*(4*w)*(w^2-t) = 40*w^3+24*w*t := by ring

theorem cubicBound (outside special incident middle mixed far : ℝ)
    (o : outside ≤ 24*103680)
    (a : special = 2*(40*(-45)^3+24*(-45)*405))
    (b : incident = 60*(40*3^3+24*3*(-459)))
    (c : middle ≤ 90*(40*3^3+24*3*189))
    (d : mixed ≤ 720*(40*(-1)^3+24*135))
    (e : far ≤ 360*(40+24*45)) :
    outside+special+incident+middle+mixed+far ≤ -3565440 := by
  linarith

#print axioms projectionEquality
#print axioms secondVariation
#print axioms nonedge
#print axioms edgeTerm
#print axioms cubicBound
end
end M22
