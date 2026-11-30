-- Prove2me | solution 1 for RSGPaper.QuarticProfileDegree.primary_fourth
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:09:02.780196+00:00
-- url     : https://prove2.me/submissions/8bce940d-7c0d-4a5f-bfac-a78a2841559d

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

section

set_option autoImplicit false

namespace RSGPaper.BooleanMonomials

variable {k : ℕ}

def support (x : Cube k) : Finset (Fin k) := Finset.univ.filter fun i => x i = 1

def cubeEquiv (k : ℕ) : Finset (Fin k) ≃ Cube k where
  toFun := indicator
  invFun := support
  left_inv := by
    intro A
    ext i
    by_cases hi : i ∈ A <;> simp [support, indicator, hi]
  right_inv := by
    intro x
    funext i
    have binary : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    rcases binary (x i) with no | yes
    · simp [indicator, support, no]
    · simp [indicator, support, yes]

theorem monomial_indicator (A B : Finset (Fin k)) :
    monomial A (indicator B) = if A ⊆ B then 1 else 0 := by
  classical
  by_cases subset : A ⊆ B
  · rw [if_pos subset]
    apply Finset.prod_eq_one
    intro i inside
    simp [indicator,subset inside]
  · rw [if_neg subset]
    obtain ⟨i,inside,outside⟩ := Finset.not_subset.mp subset
    apply Finset.prod_eq_zero inside
    simp [indicator,outside]

theorem eval_indicator (coeff : Coefficients k) (B : Finset (Fin k)) :
    eval coeff (indicator B) = ∑ A ∈ B.powerset, coeff A := by
  classical
  have regions : (Finset.univ.filter fun A : Finset (Fin k) => A ⊆ B) = B.powerset := by
    ext A
    simp [Finset.mem_powerset]
  simp only [eval, monomial_indicator, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, regions]

theorem eval_sub (a b : Coefficients k) (x : Cube k) :
    eval (a - b) x = eval a x - eval b x := by
  simp [eval, sub_mul, Finset.sum_sub_distrib]

theorem coefficients_zero (coeff : Coefficients k) (evaluates : ∀ x, eval coeff x = 0) :
    ∀ A, coeff A = 0 := by
  classical
  have claim (n : ℕ) : ∀ A : Finset (Fin k), A.card = n → coeff A = 0 := by
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro A nEq
      have zero := evaluates (indicator A)
      rw [eval_indicator] at zero
      rw [Finset.sum_eq_single A] at zero
      · exact zero
      · intro B takes different
        have subset : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp takes,different⟩
        have card : B.card < A.card := Finset.card_lt_card subset
        exact smaller B.card (nEq ▸ card) B rfl
      · intro fact
        exact (fact (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim
  intro A
  exact claim A.card A rfl

theorem eval_injective (k : ℕ) : Function.Injective (@eval k) := by
  intro a b equal
  have zero (x : Cube k) : eval (a - b) x = 0 := by rw [eval_sub, congrFun equal x, sub_self]
  funext A
  exact sub_eq_zero.mp (coefficients_zero (a - b) zero A)

theorem eval_bijective (k : ℕ) : Function.Bijective (@eval k) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨eval_injective k, Fintype.card_congr (Equiv.arrowCongr (cubeEquiv k) (Equiv.refl Bit))⟩

noncomputable def coefficients (f : Cube k → Bit) : Coefficients k :=
  (Equiv.ofBijective (@eval k) (eval_bijective k)).symm f

@[simp] theorem eval_coefficients (f : Cube k → Bit) : eval (coefficients f) = f :=
  (Equiv.ofBijective (@eval k) (eval_bijective k)).apply_symm_apply f

@[simp] theorem coefficients_eval (f : Coefficients k) : coefficients (eval f) = f :=
  (Equiv.ofBijective (@eval k) (eval_bijective k)).symm_apply_apply f

def flip (j : Fin k) (x : Cube k) : Cube k := x + indicator {j}

theorem flip_other (j i : Fin k) (distinct : i ≠ j) (x : Cube k) : flip j x i = x i := by
  simp [flip, indicator, distinct]

theorem flip_here (j : Fin k) (x : Cube k) : flip j x j = x j + 1 := by
  simp [flip, indicator]

theorem monomial_erase (A : Finset (Fin k)) (j : Fin k) (inside : j ∈ A) (x : Cube k) :
    monomial A x = x j * monomial (A.erase j) x := by
  unfold monomial
  exact (Finset.mul_prod_erase A x inside).symm

theorem monomial_flip (A : Finset (Fin k)) (j : Fin k) (x : Cube k) :
    monomial A (flip j x) + monomial A x =
      if j ∈ A then monomial (A.erase j) x else 0 := by
  classical
  have twice : ∀ b : Bit, b + b = 0 := by decide
  by_cases inside : j ∈ A
  · rw [if_pos inside, monomial_erase A j inside, monomial_erase A j inside, flip_here]
    have same : monomial (A.erase j) (flip j x) = monomial (A.erase j) x := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro i belongs
      exact flip_other j i (Finset.ne_of_mem_erase belongs) x
    rw [same]
    calc
      _ = (x j + x j) * monomial (A.erase j) x + monomial (A.erase j) x := by ring
      _ = _ := by rw [twice, zero_mul, zero_add]
  · rw [if_neg inside]
    have same : monomial A (flip j x) = monomial A x := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro i belongs
      exact flip_other j i (fun h => inside (h ▸ belongs)) x
    rw [same, twice]

theorem eval_flip_formula (c : Coefficients k) (j : Fin k) (x : Cube k) :
    eval c (flip j x) + eval c x =
      ∑ A : Finset (Fin k), if j ∈ A then c A * monomial (A.erase j) x else 0 := by
  simp only [eval, ← Finset.sum_add_distrib, ← mul_add, monomial_flip, mul_ite, mul_zero]

theorem derivative_eval (j : Fin k) (c : Coefficients k) (x : Cube k) :
    eval (derivative j c) x = eval c (flip j x) + eval c x := by
  classical
  rw [eval_flip_formula, ← Finset.sum_filter]
  have second : eval (derivative j c) x =
      ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin k) => j ∉ T), c (insert j T) * monomial T x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    by_cases mem : j ∈ T <;> simp [derivative, mem]
  rw [second]
  symm
  refine Finset.sum_nbij' (fun A : Finset (Fin k) => A.erase j) (insert j) ?_ ?_ ?_ ?_ ?_
  · intro A _
    simp
  · intro A _
    simp
  · intro A h
    exact Finset.insert_erase ((Finset.mem_filter.mp h).2)
  · intro A h
    exact Finset.erase_insert ((Finset.mem_filter.mp h).2)
  · intro A h
    rw [Finset.insert_erase ((Finset.mem_filter.mp h).2)]

theorem coefficient_flip (f : Cube k → Bit) (j : Fin k) :
    coefficients (fun x => f (flip j x) + f x) = derivative j (coefficients f) := by
  apply eval_injective k
  funext x
  rw [eval_coefficients, derivative_eval, eval_coefficients]

end RSGPaper.BooleanMonomials

end

section

set_option autoImplicit false

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def Stable (f : Cube k → Cube k) : Prop :=
  ∀ a x, scalar a f x = scalar a f 0

theorem dot_single (j : Fin k) (v : Cube k) : dot (indicator {j}) v = v j := by
  rw [dot, Finset.sum_eq_single j]
  · simp [indicator]
  · intro i _ other
    simp [indicator, other]
  · simp

theorem scalar_single (f : Cube k → Cube k) (j : Fin k) (x : Cube k) :
    scalar (indicator {j}) f x = direction (indicator {j}) (fun y => f y j) x := by
  rw [scalar, dot_single]
  rfl

private def constantCoefficients (r : Bit) : Coefficients k := fun A => if A = ∅ then r else 0

private theorem eval_constant (r : Bit) : eval (constantCoefficients (k := k) r) = fun _ => r := by
  classical
  funext x
  rw [eval, Finset.sum_eq_single ∅]
  · simp [constantCoefficients, monomial]
  · intro A _ nonempty
    simp [constantCoefficients, nonempty]
  · simp

theorem coefficient_const (r : Bit) (A : Finset (Fin k)) (nonzero : A ≠ ∅) :
    coefficients (fun _ : Cube k => r) A = 0 := by
  rw [← eval_constant r, coefficients_eval]
  simp [constantCoefficients, nonzero]

theorem singleton_forces_zero (f : Cube k → Cube k) (stable : Stable f) (j : Fin k)
    (A : Finset (Fin k)) (nonempty : A ≠ ∅) (outside : j ∉ A) :
    coefficients (coordinate f j) (insert j A) = 0 := by
  have fixed : (fun x => (coordinate f j) (BooleanMonomials.flip j x) + (coordinate f j) x) =
      (fun _ : Cube k => scalar (indicator {j}) f 0) := by
    funext x
    rw [← show scalar (indicator {j}) f x = coordinate f j (BooleanMonomials.flip j x) + coordinate f j x
      from scalar_single f j x]
    exact stable _ _
  have target := coefficient_const (scalar (indicator {j}) f 0) A nonempty
  rw [← fixed, coefficient_flip] at target
  simpa [derivative,outside] using target

theorem no_diagonal_coefficient (f : Cube k → Cube k) (stable : Stable f) (j : Fin k)
    (A : Finset (Fin k)) (large : 2 ≤ A.card) (inside : j ∈ A) :
    coefficients (coordinate f j) A = 0 := by
  have length := Finset.card_erase_add_one inside
  have nonempty : A.erase j ≠ ∅ := by
    intro h
    rw [h, Finset.card_empty] at length
    omega
  have zero := singleton_forces_zero f stable j (A.erase j) nonempty (Finset.notMem_erase j A)
  rwa [Finset.insert_erase inside] at zero

theorem eval_add (a b : Coefficients k) (x : Cube k) :
    eval (a+b) x = eval a x + eval b x := by simp [eval, add_mul, Finset.sum_add_distrib]

theorem coefficients_add (f g : Cube k → Bit) :
    coefficients (f+g) = coefficients f + coefficients g := by
  apply eval_injective k
  funext x
  rw [eval_coefficients, eval_add, eval_coefficients, eval_coefficients]
  rfl

theorem scalar_add_coords (a : Cube k) (f g : Cube k → Bit) :
    direction a (f+g) = direction a f + direction a g := by
  funext x
  change f (x+a) + g (x+a) + (f x + g x) = (f (x+a) + f x) + (g (x+a) + g x)
  abel

theorem joined_directions (a b : Cube k) (f : Cube k → Bit) :
    direction (a+b) f = direction a f + direction b f + direction a (direction b f) := by
  have twice : ∀ v : Bit, v + v = 0 := by decide
  funext x
  have reorder : x + a + b = x + (a+b) := add_assoc x a b
  change f (x+(a+b)) + f x = (f (x+a) + f x) + (f (x+b) + f x) +
    ((f ((x+a)+b) + f (x+a)) + (f (x+b) + f x))
  rw [reorder]
  calc
    _ = f (x+(a+b)) + f x + (f (x+a) + f (x+a)) + (f (x+b) + f (x+b)) + (f x + f x) := by
      rw [twice,twice,twice,add_zero,add_zero,add_zero]
    _ = _ := by abel

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

abbrev partialDirection (i : Fin k) (g : Cube k → Bit) : Cube k → Bit := direction (e i) g
noncomputable abbrev C (f : Cube k → Cube k) (i : Fin k) := coefficients (coordinate f i)

theorem indicator_insert (i : Fin k) {A : Finset (Fin k)} (outside : i ∉ A) :
    indicator (insert i A) = e i + indicator A := by
  funext j
  by_cases same : j = i
  · subst j
    simp [indicator, outside]
  · simp [indicator, same]

theorem scalar_on (A : Finset (Fin k)) (f : Cube k → Cube k) :
    (fun x => scalar (indicator A) f x) =
      ∑ i ∈ A, direction (indicator A) (coordinate f i) := by
  classical
  funext x
  simp only [scalar, dot, indicator, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.sum_apply, Pi.add_apply, coordinate, direction]
  congr 1
  ext i
  simp

theorem coeff_scalar_zero (A T : Finset (Fin k)) (f : Cube k → Cube k)
    (stable : Stable f) (nonempty : T ≠ ∅) :
    coefficients (fun x => scalar (indicator A) f x) T = 0 := by
  rw [show (fun x => scalar (indicator A) f x) = (fun _ => scalar (indicator A) f 0)
    from funext (stable (indicator A))]
  exact coefficient_const _ T nonempty

theorem coeff_partial (i : Fin k) (g : Cube k → Bit) (A : Finset (Fin k)) :
    coefficients (partialDirection i g) A = if i ∈ A then 0 else coefficients g (insert i A) := by
  exact congrFun (coefficient_flip g i) A

theorem coeff_double (i j : Fin k) (g : Cube k → Bit) (A : Finset (Fin k))
    (outsideI : i ∉ A) (outsideJ : j ∉ A) (distinct : j ≠ i) :
    coefficients (partialDirection i (partialDirection j g)) A = coefficients g (insert j (insert i A)) := by
  rw [coeff_partial, if_neg outsideI, coeff_partial]
  simp [Finset.mem_insert, distinct, outsideJ]

private theorem pair_scalar (f : Cube k → Cube k) (i j : Fin k) (ij : i ≠ j) :
    (fun x => scalar (indicator {i,j}) f x) =
      direction (e i + e j) (coordinate f i) + direction (e i + e j) (coordinate f j) := by
  rw [scalar_on, Finset.sum_insert (by simpa using ij), Finset.sum_singleton,
    indicator_insert i (by simpa using ij)]

theorem pair_coefficients (f : Cube k → Cube k) (stable : Stable f)
    (i j : Fin k) (ij : i ≠ j) (A : Finset (Fin k)) (nonempty : A ≠ ∅)
    (outsideI : i ∉ A) (outsideJ : j ∉ A) :
    C f i (insert j A) = C f j (insert i A) := by
  have h := coeff_scalar_zero {i,j} A f stable nonempty
  rw [pair_scalar f i j ij, joined_directions, joined_directions] at h
  simp only [coefficients_add, Pi.add_apply, coeff_partial i (coordinate f _) A,
    coeff_partial j (coordinate f _) A, if_neg outsideI, if_neg outsideJ,
    coeff_double i j _ A outsideI outsideJ (Ne.symm ij)] at h
  change C f i (insert i A) + C f i (insert j A) + C f i (insert j (insert i A)) +
    (C f j (insert i A) + C f j (insert j A) + C f j (insert j (insert i A))) = 0 at h
  have diag (l : Fin k) (T : Finset (Fin k)) (small : A ⊆ T) (inside : l ∈ T) (out : l ∉ A) :
      C f l T = 0 := by
    apply no_diagonal_coefficient f stable l T _ inside
    have card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨small, fun eq => out (eq ▸ inside)⟩)
    have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nonempty)
    omega
  rw [diag i _ (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) outsideI,
    diag j _ (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) outsideJ,
    diag i _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) outsideI,
    diag j _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      (Finset.mem_insert_self _ _) outsideJ, zero_add, add_zero, add_zero, add_zero] at h
  have z : ∀ a b : Bit, a+b = 0 → a=b := by decide
  exact z _ _ h

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

private theorem diag (f : Cube k → Cube k) (stable : Stable f)
    {i : Fin k} {A T : Finset (Fin k)} (nonempty : A ≠ ∅)
    (subset : A ⊆ T) (inside : i ∈ T) (outside : i ∉ A) : C f i T = 0 := by
  apply no_diagonal_coefficient f stable i T _ inside
  have card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset,fun eq => outside (eq ▸ inside)⟩)
  have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nonempty)
  omega

private theorem one_contribution (f : Cube k → Cube k) (stable : Stable f)
    (i j l : Fin k) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (A : Finset (Fin k)) (nonempty : A ≠ ∅) (iA : i ∉ A) (jA : j ∉ A) (lA : l ∉ A) :
    coefficients (direction (indicator {i,j,l}) (coordinate f i)) A =
      C f i (insert j A) + C f i (insert l A) + C f i (insert l (insert j A)) := by
  have pairOutside : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
  have singleOutside : j ∉ ({l} : Finset (Fin k)) := by simpa
  rw [indicator_insert i pairOutside, indicator_insert j singleOutside,
    joined_directions (e i) (e j + e l), joined_directions (e j) (e l),
    scalar_add_coords, scalar_add_coords]
  simp only [coefficients_add, Pi.add_apply, coeff_partial i (coordinate f i) A,
    coeff_partial j (coordinate f i) A, coeff_partial l (coordinate f i) A,
    if_neg iA, if_neg jA, if_neg lA,
    coeff_double i j _ A iA jA (Ne.symm ij),
    coeff_double i l _ A iA lA (Ne.symm il),
    coeff_double j l _ A jA lA (Ne.symm jl)]
  rw [coeff_partial l (coordinate f i) (insert j (insert i A))]
  have lOut : l ∉ insert j (insert i A) := by simp [Ne.symm jl, Ne.symm il, lA]
  rw [if_neg lOut]
  change C f i (insert i A) +
      (C f i (insert j A) + C f i (insert l A) + C f i (insert l (insert j A))) +
      (C f i (insert j (insert i A)) + C f i (insert l (insert i A)) +
        C f i (insert l (insert j (insert i A)))) = _
  have follows (T : Finset (Fin k)) (sub : A ⊆ T) (inside : i ∈ T) := diag f stable nonempty sub inside iA
  have ii : i ∈ insert i A := Finset.mem_insert_self _ _
  have sub : A ⊆ insert i A := Finset.subset_insert _ _
  rw [follows _ sub ii,
    follows _ (sub.trans (Finset.subset_insert _ _)) (Finset.mem_insert_of_mem ii),
    follows _ (sub.trans (Finset.subset_insert _ _)) (Finset.mem_insert_of_mem ii),
    follows _ ((sub.trans (Finset.subset_insert _ _)).trans (Finset.subset_insert _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ii))]
  abel

theorem triple_vanish (f : Cube k → Cube k) (stable : Stable f)
    (i j l : Fin k) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (A : Finset (Fin k)) (nonempty : A ≠ ∅) (iA : i ∉ A) (jA : j ∉ A) (lA : l ∉ A) :
    C f i (insert l (insert j A)) = 0 := by
  have h := coeff_scalar_zero {i,j,l} A f stable nonempty
  have pairOutside : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
  have singleOutside : j ∉ ({l} : Finset (Fin k)) := by simpa
  rw [scalar_on, Finset.sum_insert pairOutside, Finset.sum_insert singleOutside, Finset.sum_singleton] at h
  simp only [coefficients_add, Pi.add_apply] at h
  have sameJ : ({i,j,l} : Finset (Fin k)) = {j,i,l} := by ext x; simp only [Finset.mem_insert]; tauto
  have sameL : ({i,j,l} : Finset (Fin k)) = {l,i,j} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hj := one_contribution f stable j i l (Ne.symm ij) jl il A nonempty jA iA lA
  have hl := one_contribution f stable l i j (Ne.symm il) (Ne.symm jl) ij A nonempty lA iA jA
  rw [← sameJ] at hj
  rw [← sameL] at hl
  rw [one_contribution f stable i j l ij il jl A nonempty iA jA lA, hj, hl] at h
  have ij₁ := pair_coefficients f stable i j ij A nonempty iA jA
  have il₁ := pair_coefficients f stable i l il A nonempty iA lA
  have jl₁ := pair_coefficients f stable j l jl A nonempty jA lA
  have ij₂ := pair_coefficients f stable i j ij (insert l A) (by simp)
    (by simp [il,iA]) (by simp [jl,jA])
  have il₂ := pair_coefficients f stable i l il (insert j A) (by simp)
    (by simp [ij,iA]) (by simp [Ne.symm jl,lA])
  rw [Finset.insert_comm j l A, Finset.insert_comm i l A] at ij₂
  rw [Finset.insert_comm i j A] at il₂
  rw [← ij₁, ← il₁, ← jl₁, ← ij₂, ← il₂] at h
  have twice : ∀ x : Bit, x+x = 0 := by decide
  have reordered :
      (C f i (insert j A) + C f i (insert l A) + C f i (insert l (insert j A))) +
        ((C f i (insert j A) + C f j (insert l A) + C f i (insert l (insert j A))) +
          (C f i (insert l A) + C f j (insert l A) + C f i (insert l (insert j A)))) =
      (C f i (insert j A) + C f i (insert j A)) +
        (C f i (insert l A) + C f i (insert l A)) +
        (C f j (insert l A) + C f j (insert l A)) +
        (C f i (insert l (insert j A)) + C f i (insert l (insert j A))) +
        C f i (insert l (insert j A)) := by abel
  rw [reordered] at h
  simpa only [twice, zero_add, add_zero] using h

theorem degree_at_most_two (f : Cube k → Cube k) (stable : Stable f)
    (i : Fin k) (T : Finset (Fin k)) (large : 3 ≤ T.card) : C f i T = 0 := by
  by_cases inside : i ∈ T
  · exact no_diagonal_coefficient f stable i T (by omega) inside
  · obtain ⟨j,jT,l,lT,jl⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
    have lT' : l ∈ T.erase j := Finset.mem_erase.mpr ⟨Ne.symm jl,lT⟩
    let A := (T.erase j).erase l
    have jA : j ∉ A := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
    have iA : i ∉ A := fun h => inside (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have lA : l ∉ A := Finset.notMem_erase _ _
    have lengths := Finset.card_erase_add_one jT
    have more := Finset.card_erase_add_one lT'
    have nonempty : A ≠ ∅ := by
      intro h
      change A.card + 1 = (T.erase j).card at more
      rw [h, Finset.card_empty] at more
      omega
    have recovered : insert l (insert j A) = T := by
      rw [Finset.insert_comm, show insert l A = T.erase j from Finset.insert_erase lT', Finset.insert_erase jT]
    have ij : i ≠ j := fun h => inside (h ▸ jT)
    have il : i ≠ l := fun h => inside (h ▸ lT)
    rw [← recovered]
    exact triple_vanish f stable i j l ij il jl A nonempty iA jA lA

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def Cubic (c : Coefficients k) : Prop := ∀ T, T.card ≠ 3 → c T = 0

private theorem cubic_common (f : Cube k → Cube k) (stable : Stable f)
    (T : Finset (Fin k)) (size : T.card = 3) {i j : Fin k} (iT : i ∈ T) (jT : j ∈ T) :
    C f i (T.erase i) = C f j (T.erase j) := by
  by_cases eq : i = j
  · subst j
    rfl
  · let A := (T.erase i).erase j
    have jT' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm eq,jT⟩
    have tLen := Finset.card_erase_add_one iT
    have aLen := Finset.card_erase_add_one jT'
    have aNonempty : A ≠ ∅ := by
      intro empty
      change A.card + 1 = _ at aLen
      rw [empty, Finset.card_empty] at aLen
      omega
    have iA : i ∉ A := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
    have jA : j ∉ A := Finset.notMem_erase _ _
    have left : insert j A = T.erase i := Finset.insert_erase jT'
    have right : insert i A = T.erase j := by
      change insert i ((T.erase i).erase j) = _
      rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨eq,iT⟩)]
    exact left ▸ right ▸ pair_coefficients f stable i j eq A aNonempty iA jA

def cubicCoefficients (f : Cube k → Cube k) (T : Finset (Fin k)) : Bit :=
  if h : T.card = 3 then
    let i := T.min' (Finset.card_pos.mp (by omega))
    C f i (T.erase i)
  else 0

theorem cubic_coefficients (f : Cube k → Cube k) : Cubic (cubicCoefficients f) := by
  intro T size
  simp [cubicCoefficients, size]

theorem cubic_read (f : Cube k → Cube k) (stable : Stable f)
    (T : Finset (Fin k)) (size : T.card = 3) (i : Fin k) (iT : i ∈ T) :
    cubicCoefficients f T = C f i (T.erase i) := by
  unfold cubicCoefficients
  rw [dif_pos size]
  exact cubic_common f stable T size (Finset.min'_mem _ _) iT

def affineCoefficients (f : Cube k → Cube k) (i : Fin k) (A : Finset (Fin k)) : Bit :=
  if A.card ≤ 1 then C f i A else 0

def linearPart (f : Cube k → Cube k) : Cube k →ₗ[Bit] Cube k :=
  LinearMap.pi fun i => ∑ j : Fin k, (C f i {j}) • LinearMap.proj j

def constantPart (f : Cube k → Cube k) : Cube k :=
  fun i => C f i ∅

private theorem small_sets : (Finset.univ.filter fun A : Finset (Fin k) => A.card ≤ 1) =
    insert ∅ ((Finset.univ : Finset (Fin k)).image fun j => ({j} : Finset (Fin k))) := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro small
    by_cases empty : A = ∅
    · exact Or.inl empty
    · have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
      exact Or.inr ⟨j,hj.symm⟩
  · rintro (rfl | ⟨j,rfl⟩) <;> simp

theorem affine_eval (f : Cube k → Cube k) (i : Fin k) (x : Cube k) :
    eval (affineCoefficients f i) x = linearPart f x i + constantPart f i := by
  classical
  simp only [eval, affineCoefficients, ite_mul, zero_mul]
  rw [← Finset.sum_filter, small_sets, Finset.sum_insert, Finset.sum_image]
  · simp [monomial, constantPart, linearPart, smul_eq_mul, add_comm]
  · intro a _ b _ eq
    simpa using eq
  · simp

theorem coefficient_decomposition (f : Cube k → Cube k) (stable : Stable f) (i : Fin k) :
    C f i = derivative i (cubicCoefficients f) + affineCoefficients f i := by
  funext A
  change C f i A = derivative i (cubicCoefficients f) A + affineCoefficients f i A
  by_cases small : A.card ≤ 1
  · have vanish : derivative i (cubicCoefficients f) A = 0 := by
      by_cases iA : i ∈ A
      · simp [derivative,iA]
      · rw [derivative, if_neg iA]
        apply cubic_coefficients
        rw [Finset.card_insert_of_notMem iA]
        omega
    rw [vanish, affineCoefficients, if_pos small, zero_add]
  · rw [affineCoefficients, if_neg small, add_zero]
    by_cases iA : i ∈ A
    · simpa [derivative,iA] using no_diagonal_coefficient f stable i A (by omega) iA
    · rw [derivative, if_neg iA]
      by_cases size : A.card = 2
      · rw [cubic_read f stable (insert i A) (by simp [Finset.card_insert_of_notMem iA,size])
          i (Finset.mem_insert_self _ _), Finset.erase_insert iA]
      · have no : (insert i A).card ≠ 3 := by rw [Finset.card_insert_of_notMem iA]; omega
        rw [cubic_coefficients f _ no]
        exact degree_at_most_two f stable i A (by omega)

theorem exists_cubic_affine (f : Cube k → Cube k) (stable : Stable f) :
    ∃ (c : Coefficients k) (A : Cube k →ₗ[Bit] Cube k) (b : Cube k), Cubic c ∧
      ∀ x, f x = gradient c x + A x + b := by
  refine ⟨cubicCoefficients f, linearPart f, constantPart f, cubic_coefficients f, ?_⟩
  intro x
  funext i
  have h := congrArg (fun cs => eval cs x) (coefficient_decomposition f stable i)
  rw [eval_add, affine_eval] at h
  have base := congrFun (eval_coefficients (coordinate f i)) x
  change eval (C f i) x = f x i at base
  rw [base] at h
  change f x i = eval (derivative i (cubicCoefficients f)) x + linearPart f x i + constantPart f i
  exact h.trans (add_assoc _ _ _).symm

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

theorem dotLinear_read (a b : Cube k) : dotLinear a b = dot a b := by
  simp [dotLinear, dot, LinearMap.sum_apply, smul_eq_mul]

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem dot_swap (u v : Cube m) : dot u v = dot v u := by
  simp only [dot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dot_left_add (u v z : Cube m) : dot (u+v) z = dot u z+dot v z := by
  rw [dot_swap (u+v),dot_right_add,dot_swap z u,dot_swap z v]

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace RSGPaper.QuarticGraphSteps

open RSGPaper
open RSGRecognition

variable {d r : Channel → ℕ}

@[simp] theorem primary_at (j : Channel) (copy : Bool) (a : Pos (d j)) :
    primaryGeometry j copy a (primary j copy) = a := Pi.single_eq_same _ _

theorem primary_away (j : Channel) (copy : Bool) (a : Pos (d j)) (i : Factor)
    (ne : i ≠ primary j copy) : primaryGeometry j copy a i = 0 := Pi.single_eq_of_ne ne _

@[simp] theorem binary_at (extra : Bool) :
    binaryGeometry (d := d) extra (.inr extra) = (1 : Pos 1) := Pi.single_eq_same _ _

theorem binary_away (extra : Bool) (i : Factor) (ne : i ≠ .inr extra) :
    binaryGeometry (d := d) extra i = 0 := Pi.single_eq_of_ne ne _

@[simp] theorem binary_at_primary (extra : Bool) (j : Channel) (copy : Bool) :
    binaryGeometry (d := d) extra (primary j copy) = 0 := binary_away _ _ (by simp)

@[simp] theorem primary_at_extra (j : Channel) (copy : Bool) (a : Pos (d j)) (extra : Bool) :
    primaryGeometry j copy a (.inr extra) = 0 := primary_away _ _ _ _ (by simp)

end RSGPaper.QuarticGraphSteps

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticStepUniqueness

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors

variable {d r : Channel → ℕ}

def activePrimaries (p : Positions d) : Finset (Channel × Bool) :=
  Finset.univ.filter fun i => p (primary i.1 i.2) ≠ 0

theorem active_primary (j : Channel) (copy : Bool) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (primaryGeometry j copy a) = {(j,copy)} := by
  ext ⟨k,other⟩
  by_cases eq : (k,other) = (j,copy)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp [activePrimaries,nz]
  · have ne : primary k other ≠ primary j copy := fun h => eq (Sum.inl.inj h)
    simp [activePrimaries,primary_away j copy a _ ne,eq]

theorem active_binary (extra : Bool) : activePrimaries (binaryGeometry (d := d) extra) = ∅ := by
  ext ⟨_,_⟩
  simp [activePrimaries]

theorem active_clause (a : (j : Channel) → Pos (d j)) (nz : ∀ j, a j ≠ 0) :
    activePrimaries (clause a) = Finset.univ.image (fun j : Channel => (j,false)) := by
  ext ⟨j,copy⟩
  simp only [activePrimaries,Finset.mem_filter,Finset.mem_univ,true_and]
  cases copy
  · change a j ≠ 0 ↔ (j,false) ∈ Finset.univ.image (fun k : Channel => (k,false))
    simp [nz j]
  · change (0 : Pos (d j)) ≠ 0 ↔ (j,true) ∈ Finset.univ.image (fun k : Channel => (k,false))
    simp

theorem active_comparison (j : Channel) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (comparison j a) = {(j,false),(j,true)} := by
  ext ⟨k,copy⟩
  by_cases eq : k = j
  · subst k
    cases copy <;> simp [activePrimaries,comparison,Pi.add_apply,primary_away,nz]
  · cases copy <;> simp [activePrimaries,comparison,Pi.add_apply,primary_away,eq]

theorem active_guard (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) (j : Channel)
    (copy : Bool) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (guard high j copy a) = {(j,copy)} := by
  rw [← active_primary j copy a nz]
  ext ⟨k,other⟩
  simp [activePrimaries,QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply]

theorem clause_primary_count (a : (j : Channel) → Pos (d j)) (nz : ∀ j, a j ≠ 0) :
    (activePrimaries (clause a)).card = 7 := by
  rw [active_clause a nz,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

theorem guards_marker (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) (j : Channel)
    (copy : Bool) (a : Pos (d j)) : guard high j copy a marker = (1 : Pos 1) := by
  simp [QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply,binary_away (d := d) true marker (by decide)]

theorem high_nonzero {j : Channel} (high : Pos (d j) →ₗ[Bit] Bit) {a : Pos (d j)}
    (one : high a = 1) : a ≠ 0 := by
  intro zero
  rw [zero,map_zero] at one
  exact zero_ne_one one

def constructorOf (p : Positions d) : ℕ :=
  let n := (activePrimaries p).card
  if n = 0 then 0 else if n = 7 then 1 else if n = 2 then 2 else if p marker = 0 then 3 else 4

def Step.constructor : Step d → ℕ
  | .binary _ => 0
  | .clause _ => 1
  | .comparison _ _ => 2
  | .primary _ _ _ => 3
  | .guard _ _ _ => 4

theorem constructor_read (R : Rules d r) (s : Step d) (valid : Valid R s) :
    constructorOf (position R s) = Step.constructor s := by
  cases s with
  | primary j copy a =>
    have nz := high_nonzero (R.high j) (R.geometry_high j a valid)
    simp [constructorOf,position,Step.constructor,active_primary j copy a nz]
  | binary extra => simp [constructorOf,position,Step.constructor,active_binary]
  | clause a =>
    have nz (j : Channel) := high_nonzero (R.high j) (R.clauses_high a valid j)
    simp [constructorOf,position,Step.constructor,clause_primary_count a nz]
  | comparison j a =>
    have nz : a ≠ 0 := valid
    simp [constructorOf,position,Step.constructor,active_comparison j a nz]
  | guard j copy a =>
    have nz : a ≠ 0 := valid
    simp [constructorOf,position,Step.constructor,active_guard R.high j copy a nz,guards_marker]

theorem position_injective (R : Rules d r) (s t : Step d) (validS : Valid R s) (validT : Valid R t)
    (same : position R s = position R t) : s = t := by
  have kind := (constructor_read R s validS).symm.trans
    ((congrArg constructorOf same).trans (constructor_read R t validT))
  have active := congrArg activePrimaries same
  cases s <;> cases t <;> try { simp [Step.constructor] at kind }
  case primary.primary j copy a k other b =>
    change primaryGeometry j copy a = primaryGeometry k other b at same
    change activePrimaries (primaryGeometry j copy a) = activePrimaries (primaryGeometry k other b) at active
    rw [active_primary j copy a (high_nonzero (R.high j) (R.geometry_high j a validS)),
      active_primary k other b (high_nonzero (R.high k) (R.geometry_high k b validT))] at active
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.singleton_injective active)
    have eq := congrFun same (primary j copy)
    simp only [primary_at] at eq
    rw [eq]
  case binary.binary extra other =>
    change binaryGeometry (d := d) extra = binaryGeometry (d := d) other at same
    cases extra <;> cases other <;> try rfl
    · have read := congrFun same marker
      simp [binary_away (d := d) true marker (by decide)] at read
    · have read := congrFun same marker
      simp [binary_away (d := d) true marker (by decide)] at read
  case clause.clause a b =>
    have eq : a = b := funext fun j => congrFun same (primary j false)
    rw [eq]
  case comparison.comparison j a k b =>
    change comparison j a = comparison k b at same
    change activePrimaries (comparison j a) = activePrimaries (comparison k b) at active
    rw [active_comparison j a validS,active_comparison k b validT] at active
    have mem : (j,false) ∈ ({(k,false),(k,true)} : Finset (Channel × Bool)) := by
      rw [← active]
      simp
    have eq : j = k := by simpa using mem
    subst k
    have read := congrFun same (primary j false)
    simp [comparison,Pi.add_apply,primary_away] at read
    rw [read]
  case guard.guard j copy a k other b =>
    change guard R.high j copy a = guard R.high k other b at same
    change activePrimaries (guard R.high j copy a) = activePrimaries (guard R.high k other b) at active
    rw [active_guard R.high j copy a validS,active_guard R.high k other b validT] at active
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.singleton_injective active)
    have eq := congrFun same (primary j copy)
    simp [QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply] at eq
    rw [eq]

end RSGPaper.QuarticStepUniqueness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable section

namespace RSGPaper.QuarticPalette

open QuarticGraphSteps
open QuarticGraphColors
open QuarticStepUniqueness
open ColorRemovalGraph
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

theorem raw_at (R : Rules d r) (w : Vertex d r) (s : Step d) (fits : Matches R w s) :
    rawColor R w = some (w.1,rows R s w.2) := by
  have available : ∃ t, Matches R w t := ⟨s,fits⟩
  have equal := position_injective R available.choose s available.choose_spec.1 fits.1
    (available.choose_spec.2.1.trans fits.2.1.symm)
  rw [rawColor,dif_pos available,equal]

theorem raw_exists (R : Rules d r) (w : Vertex d r) :
    rawColor R w ≠ none ↔ ∃ s, Matches R w s := by
  constructor
  · intro h
    by_contra missing
    exact h (by rw [rawColor,dif_neg missing])
  · rintro ⟨s,fits⟩
    rw [raw_at R w s fits]
    exact Option.some_ne_none _

theorem same_step (R : Rules d r) (a b : Vertex d r) (s : Step d)
    (fits : Matches R a s) (same_color : rawColor R a = rawColor R b) : Matches R b s := by
  have known : rawColor R b ≠ none := by
    rw [← same_color]
    exact (raw_exists R a).mpr ⟨s,fits⟩
  obtain ⟨t,other⟩ := (raw_exists R b).mp known
  rw [raw_at R a s fits,raw_at R b t other] at same_color
  have step : s = t := position_injective R s t fits.1 other.1
    (fits.2.1.trans ((Prod.mk.inj (Option.some.inj same_color)).1.trans other.2.1.symm))
  simpa only [step] using other

theorem same_rows (R : Rules d r) (a b : Vertex d r) (s : Step d)
    (fits : Matches R a s) (same_color : rawColor R a = rawColor R b) : rows R s a.2 = rows R s b.2 := by
  have other := same_step R a b s fits same_color
  rw [raw_at R a s fits,raw_at R b s other] at same_color
  exact (Prod.mk.inj (Option.some.inj same_color)).2

theorem classify_color (R : Rules d r) (a b : Vertex d r) :
    classify R a = classify R b ↔ rawColor R a = rawColor R b := by
  by_cases ha : rawColor R a = none <;> by_cases hb : rawColor R b = none
  · simp [classify,ha,hb]
  · simp [classify,ha,hb,Ne.symm hb]
  · simp [classify,ha,hb]
  · simp [classify,ha,hb,colorIndex]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

end RSGPaper.QuarticPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticGeometry

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

theorem independently_constant {P Q : Type} (f : P → ZMod 2) (g : Q → ZMod 2)
    (keeps : ∀ x y, f x+g y = 0) (p₀ : P) (q₀ : Q) :
    (∀ x, f x = f p₀) ∧ (∀ y, g y = g q₀) := by
  constructor
  · intro x
    exact add_right_cancel ((keeps x q₀).trans (keeps p₀ q₀).symm)
  · intro y
    exact add_left_cancel ((keeps p₀ y).trans (keeps p₀ q₀).symm)

end RSGPaper.QuarticGeometry

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticLabelAction

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem map_member {A B : Type} {f g : A → B} {rows : List A}
    (equal : rows.map f = rows.map g) (a : A) (member : a ∈ rows) : f a = g a := by
  induction rows with
  | nil => simp at member
  | cons b rest ih =>
    have read := List.cons.inj equal
    rcases List.mem_cons.mp member with rfl | tail
    · exact read.1
    · exact ih read.2 tail

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

end RSGPaper.QuarticLabelAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticDifferenceDegree

open BooleanMonomials

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

def Kills : ℕ → (A → Bit) → Prop
  | 0,f => f = 0
  | n+1,f => ∀ a, Kills n (QuarticJointGuards.delta a f)

def shift (a : A) (f : A → Bit) : A → Bit := fun x => f (x+a)

theorem delta_zero (a : A) : QuarticJointGuards.delta a (0 : A → Bit) = 0 := by
  funext x
  change (0 : Bit)+0=0
  simp

theorem kills_zero (n : ℕ) : Kills n (0 : A → Bit) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    intro a
    rw [delta_zero]
    exact ih

theorem kills_later (n : ℕ) (f : A → Bit) (h : Kills n f) : Kills (n+1) f := by
  induction n generalizing f with
  | zero =>
    change f = 0 at h
    rw [h]
    exact kills_zero _
  | succ n ih =>
    intro a
    exact ih _ (h a)

theorem kills_mono (n m : ℕ) (h : n ≤ m) (f : A → Bit) (hf : Kills n f) : Kills m f := by
  induction m, h using Nat.le_induction with
  | base => exact hf
  | succ m _ ih => exact kills_later m f ih

theorem delta_add (a : A) (f g : A → Bit) : QuarticJointGuards.delta a (f+g) = QuarticJointGuards.delta a f+QuarticJointGuards.delta a g := by
  funext x
  change f (x+a)+g (x+a)+(f x+g x) = f (x+a)+f x+(g (x+a)+g x)
  abel

theorem kills_add (n : ℕ) (f g : A → Bit) (hf : Kills n f) (hg : Kills n g) : Kills n (f+g) := by
  induction n generalizing f g with
  | zero =>
    change f = 0 at hf
    change g = 0 at hg
    change f+g=0
    simp [hf,hg]
  | succ n ih =>
    intro a
    rw [delta_add]
    exact ih _ _ (hf a) (hg a)

theorem delta_shift (a b : A) (f : A → Bit) : QuarticJointGuards.delta b (shift a f) = shift a (QuarticJointGuards.delta b f) := by
  funext x
  simp only [QuarticJointGuards.delta,shift,add_assoc,add_comm a b]

theorem kills_shift (n : ℕ) (a : A) (f : A → Bit) (hf : Kills n f) : Kills n (shift a f) := by
  induction n generalizing f with
  | zero =>
    change f=0 at hf
    subst f
    rfl
  | succ n ih =>
    intro b
    rw [delta_shift]
    exact ih _ (hf b)

theorem delta_product (a : A) (f g : A → Bit) :
    QuarticJointGuards.delta a (f*g) = QuarticJointGuards.delta a f * shift a g + f * QuarticJointGuards.delta a g := by
  funext x
  change f (x+a)*g (x+a)+f x*g x =
    (f (x+a)+f x)*g (x+a)+f x*(g (x+a)+g x)
  calc
    _ = f (x+a)*g (x+a)+f x*g x+(f x*g (x+a)+f x*g (x+a)) := by
      rw [QuarticCayley.double,add_zero]
    _ = _ := by ring

theorem kills_product (m n : ℕ) (f g : A → Bit) (hf : Kills (m+1) f) (hg : Kills (n+1) g) :
    Kills (m+n+1) (f*g) := by
  have bound (total : ℕ) : ∀ m n : ℕ, m+n = total → ∀ f g : A → Bit,
      Kills (m+1) f → Kills (n+1) g → Kills (m+n+1) (f*g) := by
    induction total using Nat.strong_induction_on with
    | h total smaller =>
      intro p q sum u v hu hv a
      rw [delta_product]
      apply kills_add
      · cases p with
        | zero =>
          have vanish : QuarticJointGuards.delta a u = 0 := hu a
          rw [vanish,zero_mul]
          exact kills_zero _
        | succ p =>
          have lower := smaller (p+q) (by omega) p q rfl (QuarticJointGuards.delta a u)
            (shift a v) (hu a) (kills_shift _ a v hv)
          simpa only [Nat.succ_add] using lower
      · cases q with
        | zero =>
          have vanish : QuarticJointGuards.delta a v = 0 := hv a
          rw [vanish,mul_zero]
          exact kills_zero _
        | succ q => exact smaller (p+q) (by omega) p q rfl u (QuarticJointGuards.delta a v) hu (hv a)
  exact bound (m+n) m n rfl f g hf hg

theorem kills_constant (c : Bit) : Kills 1 (fun _ : A => c) := by
  intro a
  funext x
  exact QuarticCayley.double c

theorem kills_linear (f : A →ₗ[Bit] Bit) : Kills 2 f := by
  intro a
  have constant : QuarticJointGuards.delta a f = fun _ => f a := by
    funext x
    simp only [QuarticJointGuards.delta,map_add]
    rw [add_right_comm,QuarticCayley.double,zero_add]
  rw [constant]
  exact kills_constant _

theorem kills_smul (n : ℕ) (c : Bit) (f : A → Bit) (h : Kills n f) : Kills n (c•f) := by
  have bit : ∀ b : Bit, b=0 ∨ b=1 := by decide
  rcases bit c with rfl | rfl
  · rw [zero_smul]
    exact kills_zero _
  · rwa [one_smul]

theorem kills_sum {I : Type} (n : ℕ) (s : Finset I) (f : I → A → Bit)
    (h : ∀ i ∈ s, Kills n (f i)) : Kills n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (kills_zero n : Kills n (0 : A → Bit))
  | @insert i s outside ih =>
    rw [Finset.sum_insert outside]
    exact kills_add n _ _ (h i (Finset.mem_insert_self _ _)) (ih fun j mem => h j (Finset.mem_insert_of_mem mem))

theorem kills_product_linear {I : Type} (s : Finset I) (forms : I → A →ₗ[Bit] Bit) :
    Kills (s.card+1) (∏ i ∈ s, (forms i : A → Bit)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_add,Finset.prod_empty]
    change Kills 1 (fun _ : A => (1 : Bit))
    exact kills_constant 1
  | @insert i s outside ih =>
    rw [Finset.prod_insert outside,Finset.card_insert_of_notMem outside]
    simpa only [Nat.one_add] using kills_product 1 s.card _ _ (kills_linear (forms i)) ih

theorem kills_precompose (n : ℕ) (f : B → Bit) (map : A →ₗ[Bit] B) (hf : Kills n f) : Kills n (f ∘ map) := by
  induction n generalizing f with
  | zero =>
    change f=0 at hf
    subst f
    rfl
  | succ n ih =>
    intro a
    have eq : QuarticJointGuards.delta a (f ∘ map) = QuarticJointGuards.delta (map a) f ∘ map := by
      funext x
      simp [QuarticJointGuards.delta,map_add]
    rw [eq]
    exact ih _ (hf (map a))

variable {k : ℕ}

theorem kills_monomial (s : Finset (Fin k)) : Kills (s.card+1) (monomial s) := by
  have expand : monomial s = ∏ i ∈ s, (LinearMap.proj i : Cube k →ₗ[Bit] Bit).toFun := by
    funext x
    simp [monomial,Finset.prod_apply,LinearMap.proj_apply]
  rw [expand]
  exact kills_product_linear s (fun i => LinearMap.proj i)

theorem kills_eval (c : Coefficients k) (degree : ℕ) (bound : ∀ s, degree < s.card → c s = 0) :
    Kills (degree+1) (eval c) := by
  have expand : eval c = ∑ s : Finset (Fin k), c s • monomial s := by
    funext x
    simp [eval,Finset.sum_apply,smul_eq_mul]
  rw [expand]
  apply kills_sum
  intro s _
  by_cases good : s.card ≤ degree
  · exact kills_smul _ _ _ (kills_mono _ _ (Nat.add_le_add_right good 1) _ (kills_monomial s))
  · rw [bound s (Nat.lt_of_not_ge good),zero_smul]
    exact kills_zero _

theorem kills_gradient (c : Coefficients k) (degree : ℕ) (bound : ∀ s, degree+1 < s.card → c s = 0)
    (i : Fin k) : Kills (degree+1) (fun x => CubicGauge.gradient c x i) := by
  change Kills (degree+1) (eval (derivative i c))
  apply kills_eval
  intro s large
  unfold derivative
  split
  · rfl
  · rename_i outside
    apply bound
    rw [Finset.card_insert_of_notMem outside]
    omega

end RSGPaper.QuarticDifferenceDegree

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticPotential

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

def Integrable (f : Cube k → Cube k) : Prop :=
  (∀ i, partialDirection i (coordinate f i) = 0) ∧
    ∀ i j, i ≠ j → partialDirection j (coordinate f i) = partialDirection i (coordinate f j)

theorem coeff_zero_function (A : Finset (Fin k)) : coefficients (0 : Cube k → Bit) A = 0 := by
  have zero : eval (0 : Coefficients k) = (0 : Cube k → Bit) := by
    funext x
    simp [eval]
  rw [← zero,coefficients_eval]
  rfl

theorem independent_coeff (f : Cube k → Bit) (j : Fin k) (no : partialDirection j f = 0)
    (T : Finset (Fin k)) (has : j ∈ T) : coefficients f T = 0 := by
  have bit := coeff_partial j f (T.erase j)
  rw [no,coeff_zero_function,if_neg (Finset.notMem_erase j T),Finset.insert_erase has] at bit
  exact bit.symm

theorem potential_common (f : Cube k → Cube k) (integrable : Integrable f)
    (T : Finset (Fin k)) {i j : Fin k} (iT : i ∈ T) (jT : j ∈ T) :
    C f i (T.erase i) = C f j (T.erase j) := by
  by_cases eq : i = j
  · subst j
    rfl
  · let A := (T.erase i).erase j
    have jT' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm eq,jT⟩
    have iA : i ∉ A := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
    have jA : j ∉ A := Finset.notMem_erase _ _
    have first : insert j A = T.erase i := Finset.insert_erase jT'
    have second : insert i A = T.erase j := by
      change insert i ((T.erase i).erase j) = _
      rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨eq,iT⟩)]
    have partialEq := congrArg (fun g => coefficients g A) (integrable.2 i j eq)
    rw [coeff_partial, coeff_partial, if_neg jA, if_neg iA, first,second] at partialEq
    exact partialEq

def potential (f : Cube k → Cube k) (T : Finset (Fin k)) : Bit :=
  if h : T.Nonempty then
    let i := T.min' h
    C f i (T.erase i)
  else 0

theorem potential_read (f : Cube k → Cube k) (integrable : Integrable f)
    (T : Finset (Fin k)) (i : Fin k) (iT : i ∈ T) :
    potential f T = C f i (T.erase i) := by
  have h : T.Nonempty := ⟨i,iT⟩
  rw [potential,dif_pos h]
  exact potential_common f integrable T (Finset.min'_mem _ _) iT

theorem integrate (f : Cube k → Cube k) (integrable : Integrable f) : gradient (potential f) = f := by
  funext x i
  have deriv : derivative i (potential f) = C f i := by
    funext T
    by_cases iT : i ∈ T
    · rw [derivative,if_pos iT]
      exact (independent_coeff (coordinate f i) i (integrable.1 i) T iT).symm
    · rw [derivative,if_neg iT,potential_read f integrable _ i (Finset.mem_insert_self _ _),Finset.erase_insert iT]
  change eval (derivative i (potential f)) x = coordinate f i x
  rw [deriv]
  exact congrFun (eval_coefficients (coordinate f i)) x

theorem no_repeated_group {g : ℕ} (grp : Fin k → Fin g) (f : Cube k → Cube k)
    (integrable : Integrable f)
    (sparse : ∀ i j, grp i = grp j → partialDirection j (coordinate f i) = 0)
    (T : Finset (Fin k)) {i j : Fin k} (iT : i ∈ T) (jT : j ∈ T)
    (ne : i ≠ j) (same : grp i = grp j) : potential f T = 0 := by
  rw [potential_read f integrable T i iT]
  exact independent_coeff (coordinate f i) j (sparse i j same) (T.erase i)
    (Finset.mem_erase.mpr ⟨Ne.symm ne,jT⟩)

theorem degree_bound {g : ℕ} (grp : Fin k → Fin g) (f : Cube k → Cube k)
    (integrable : Integrable f)
    (sparse : ∀ i j, grp i = grp j → partialDirection j (coordinate f i) = 0)
    (T : Finset (Fin k)) (large : g < T.card) : potential f T = 0 := by
  classical
  by_contra nonzero
  have inj : Set.InjOn grp (T : Set (Fin k)) := by
    intro i iT j jT same
    by_contra ne
    exact nonzero (no_repeated_group grp f integrable sparse T iT jT ne same)
  have sizes := Finset.card_image_of_injOn inj
  have cap : (T.image grp).card ≤ g := (Finset.card_le_univ _).trans_eq (Fintype.card_fin g)
  omega

end RSGPaper.QuarticPotential

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticGaugeCoordinates

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar

abbrev Index (m : ℕ) := Fin m ⊕ Fin m ⊕ Unit
abbrev dimension (m : ℕ) := Fintype.card (Index m)

variable {m : ℕ}

def read (x : Position m) : Index m → Bit
  | .inl i => x.1 i
  | .inr (.inl i) => x.2.1 i
  | .inr (.inr _) => x.2.2

def address (m : ℕ) : Index m ≃ Fin (dimension m) := Fintype.equivFin _

def coordinates (m : ℕ) : Position m ≃ₗ[Bit] Cube (dimension m) where
  toFun x i := read x ((address m).symm i)
  invFun y :=
    (fun i => y (address m (.inl i)),fun i => y (address m (.inr (.inl i))),y (address m (.inr (.inr ()))))
  left_inv x := by
    apply Prod.ext
    · funext i
      change read x ((address m).symm (address m (.inl i))) = x.1 i
      rw [Equiv.symm_apply_apply]
      rfl
    · apply Prod.ext
      · funext i
        change read x ((address m).symm (address m (.inr (.inl i)))) = x.2.1 i
        rw [Equiv.symm_apply_apply]
        rfl
      · change read x ((address m).symm (address m (.inr (.inr ())))) = x.2.2
        rw [Equiv.symm_apply_apply]
        rfl
  right_inv y := by
    funext j
    let i := (address m).symm j
    rw [← (address m).apply_symm_apply j]
    change read (_,_,_) ((address m).symm (address m i)) = y (address m i)
    rw [Equiv.symm_apply_apply]
    rcases i with i | (i | i)
    · rfl
    · rfl
    · cases i
      rfl
  map_add' x y := by
    funext j
    change read (x+y) ((address m).symm j) = read x ((address m).symm j) + read y ((address m).symm j)
    rcases (address m).symm j with i | (i | i) <;> rfl
  map_smul' c x := by
    funext j
    change read (c•x) ((address m).symm j) = c * read x ((address m).symm j)
    rcases (address m).symm j with i | (i | i) <;> rfl

theorem dot_coordinates (x y : Position m) :
    dot (coordinates m x) (coordinates m y) = pairing x y := by
  change (∑ j, read x ((address m).symm j) * read y ((address m).symm j)) = pairing x y
  rw [Fintype.sum_equiv (address m).symm _ (fun i => read x i * read y i) (fun _ => rfl)]
  simp [Fintype.sum_sum_type,read,pairing,dot,add_assoc]

def scalarNative (a : Position m) (f : Position m → Position m) (x : Position m) : Bit :=
  pairing a (f (x+a)+f x)

def inCoordinates (f : Position m → Position m) (y : Cube (dimension m)) : Cube (dimension m) :=
  coordinates m (f ((coordinates m).symm y))

theorem scalar_coordinates (f : Position m → Position m) (a x : Position m) :
    scalar (coordinates m a) (inCoordinates f) (coordinates m x) = scalarNative a f x := by
  unfold scalar scalarNative inCoordinates
  rw [← (coordinates m).map_add x a,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    ← map_add (coordinates m),dot_coordinates]

theorem stable_coordinates (f : Position m → Position m)
    (regular : ∀ a x, scalarNative a f x = scalarNative a f 0) : Stable (inCoordinates f) := by
  intro a x
  obtain ⟨a,rfl⟩ := (coordinates m).surjective a
  obtain ⟨x,rfl⟩ := (coordinates m).surjective x
  rw [← map_zero (coordinates m),scalar_coordinates,scalar_coordinates]
  exact regular a x

theorem cubic_of_constant_comparisons (f : Position m → Position m)
    (regular : ∀ a x, scalarNative a f x = scalarNative a f 0) :
    ∃ (c : Coefficients (dimension m)) (A : Cube (dimension m) →ₗ[Bit] Cube (dimension m))
      (b : Cube (dimension m)), Cubic c ∧ ∀ x, coordinates m (f x) = gradient c (coordinates m x) + A (coordinates m x) + b := by
  obtain ⟨c,A,b,cubic,profile⟩ := exists_cubic_affine (inCoordinates f) (stable_coordinates f regular)
  refine ⟨c,A,b,cubic,fun x => ?_⟩
  simpa only [inCoordinates,LinearEquiv.symm_apply_apply] using profile (coordinates m x)

end RSGPaper.QuarticGaugeCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticLiteralDirection

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticSliceCoefficients

theorem blocks_first_read (data : ℕ) (u : Cube (nativeWidth data)) (i : Fin (fieldWidth data)) :
    (blocks data u).1 i = u (i.castAdd (fieldWidth data+fieldWidth data)) := rfl

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticDataGuards

open BooleanMonomials
open CubicGauge
open QuarticPotential

variable {k : ℕ}

theorem ignores_axis (D : Cube k → Cube k) (i : Fin k)
    (zero : partialDirection i (coordinate D i) = 0) (x : Cube k) : D (x+e i) i = D x i := by
  have displacement := congrFun zero x
  change D (x+e i) i+D x i = 0 at displacement
  exact add_right_cancel (displacement.trans (QuarticCayley.double (D x i)).symm)

/-- Once both outputs ignore their own input, their two-coordinate scalar row records the mixed derivatives. -/
theorem mixed_row (D : Cube k → Cube k) (i j : Fin k)
    (own_i : partialDirection i (coordinate D i) = 0)
    (own_j : partialDirection j (coordinate D j) = 0) (x : Cube k) :
    scalar (e i+e j) D x = partialDirection j (coordinate D i) x + partialDirection i (coordinate D j) x := by
  unfold scalar
  rw [QuarticFirstPolar.dot_left_add,dot_single,dot_single]
  change D (x+(e i+e j)) i + D x i + (D (x+(e i+e j)) j + D x j) = _
  have swap : x+(e i+e j) = (x+e j)+e i := by abel
  have left : D (x+(e i+e j)) i = D (x+e j) i := by
    rw [swap,ignores_axis D i own_i]
  have right : D (x+(e i+e j)) j = D (x+e i) j := by
    rw [← add_assoc,ignores_axis D j own_j]
  rw [left,right] <;> rfl

theorem integrable_of_rows (D : Cube k → Cube k) (grp : Fin k → Fin 4)
    (within_group : ∀ i j, grp i = grp j → partialDirection j (coordinate D i) = 0)
    (mixed : ∀ i j, i ≠ j → ∀ x, scalar (e i+e j) D x = 0) : Integrable D := by
  have own (i : Fin k) := within_group i i rfl
  refine ⟨own,?_⟩
  intro i j distinct
  funext x
  have value := mixed i j distinct x
  rw [mixed_row D i j (own i) (own j) x] at value
  exact add_right_cancel (value.trans (QuarticCayley.double _).symm)

end RSGPaper.QuarticDataGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticProjectedData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticNativeSecond

theorem read_at (side : ℕ) (x : Position side) (i : Fin (dataWidth side)) :
    read side x i = x.1 ((layout side).dataInput i) := rfl

theorem lift_at (side : ℕ) (x : Data side) : read side (lift side x) = x := by
  funext i
  rw [read_at]
  let u := (blocks (dataWidth side)).symm ((splitCube (dataWidth side) (dataWidth side+3)).symm (x,0),0,0)
  change u ((layout side).dataInput i) = x i
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) u).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by
      simp [u,splitCube]

structure Rules (side : ℕ) (D : Position side → Data side) : Prop where
  ignores : ∀ t, read side t = 0 → ∀ x, QuarticJointGuards.delta t D x = 0
  sameGroup : ∀ i j, group side i = group side j → ∀ x, QuarticJointGuards.delta (lift side (e j)) D x i = 0
  mixed : ∀ i j, i ≠ j → ∀ x, dot (e i+e j) (QuarticJointGuards.delta (lift side (e i+e j)) D x) = 0

theorem factor (side : ℕ) (D : Position side → Data side)
    (ignores : ∀ t, read side t = 0 → ∀ x, QuarticJointGuards.delta t D x = 0) (x : Position side) :
    D x = D (lift side (read side x)) := by
  have inKernel : read side (x + lift side (read side x)) = 0 := by
    rw [map_add,lift_at,QuarticCayley.double]
  have no_change := ignores _ inKernel (lift side (read side x))
  unfold QuarticJointGuards.delta at no_change
  rw [add_comm x (lift side (read side x)),QuarticCayley.cancel_twice] at no_change
  exact add_right_cancel (no_change.trans (QuarticCayley.double _).symm)

theorem lift_direction (side : ℕ) (D : Position side → Data side) (t x : Data side) :
    QuarticJointGuards.delta (lift side t) D (lift side x) = QuarticJointGuards.delta t (D ∘ lift side) x := by
  exact congrArg (fun z => D z + D (lift side x)) ((lift side).map_add x t).symm

theorem potential (side : ℕ) (D : Position side → Data side) (guards : Rules side D) :
    ∃ p : Coefficients (dataWidth side), (∀ x, D x = gradient p (read side x)) ∧
      (∀ S, p S ≠ 0 → Set.InjOn (group side) (S : Set (Fin (dataWidth side)))) ∧
      (∀ S, 4 < S.card → p S = 0) := by
  let D₀ := D ∘ lift side
  have sparse : ∀ i j, group side i = group side j → partialDirection j (coordinate D₀ i) = 0 := by
    intro i j same
    funext x
    have h := guards.sameGroup i j same (lift side x)
    rw [lift_direction] at h
    exact h
  have mixed : ∀ i j, i ≠ j → ∀ x, scalar (e i+e j) D₀ x = 0 := by
    intro i j distinct x
    have h := guards.mixed i j distinct (lift side x)
    rw [lift_direction] at h
    exact h
  have integrable := QuarticDataGuards.integrable_of_rows D₀ (group side) sparse mixed
  let p := QuarticPotential.potential D₀
  have representation : gradient p = D₀ := QuarticPotential.integrate D₀ integrable
  refine ⟨p,fun x => ?_,?_,QuarticPotential.degree_bound (group side) D₀ integrable sparse⟩
  · rw [representation]
    exact factor side D guards.ignores x
  · intro S nonzero i hi j hj equal
    by_contra distinct
    exact nonzero (QuarticPotential.no_repeated_group (group side) D₀ integrable sparse S hi hj distinct equal)

end RSGPaper.QuarticProjectedData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticDataTensor

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticThirdDerivatives

variable {k : ℕ}

theorem coordinate_degree (p : Coefficients k) (bound : HomogeneousBound p) (i : Fin k) :
    Kills 4 (coordinate (gradient p) i) := kills_gradient p 3 bound i

end RSGPaper.QuarticDataTensor

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticRootAction

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticColoredChart
open QuarticLabelAction
open ColorRemovalAction
open ColorRemovalAutomorphisms
open QuarticStepUniqueness

variable {d r : Channel → ℕ}

structure Pure (g : Equiv.Perm (Vertex d r)) (f : Profiles d r) : Prop where
  fixes_positions : ∀ x, (g x).1 = x.1
  label : ∀ x i, (g x).2 i = x.2 i + f i (x.1 i)

end RSGPaper.QuarticRootAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.QuarticComparisonConstraints

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

def difference (f : Profiles d r) (j : Channel) (copy : Bool) (a p : Pos (d j)) : Lab (r j) :=
  f (primary j copy) (p+a) + f (primary j copy) p

theorem comparison_equation (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (f : Profiles d r) (pure : Pure g f) (j : Channel) (a : Pos (d j)) (used : a ≠ 0)
    (ℓ : Lab (r j) →ₗ[Bit] Bit) (listed : ℓ ∈ R.comparisonRows j a) (p q : Pos (d j)) :
    ℓ (difference f j false a p) + ℓ (difference f j true a q) = 0 := by
  let s : Step d := .comparison j a
  let x : Vertex d r := (primaryGeometry j false p + primaryGeometry j true q,0)
  let y : Vertex d r := (x.1+position R s,0)
  have fits : Matches R (x+y) s := by
    refine ⟨used,(QuarticCayley.cancel_twice x.1 (position R s)).symm,?_⟩
    intro i _
    change (0 : Lab (width r i)) + 0 = 0
    exact add_zero _
  have raw := ((classify_color R _ _).mp (by
    show classify R (g x+g y) = classify R (x+y)
    exact keeps x y)).symm
  have equal := same_rows R (x+y) (g x+g y) s fits raw
  change (R.comparisonRows j a).map (fun row => row ((x+y).2 (primary j false) + (x+y).2 (primary j true))) =
    (R.comparisonRows j a).map (fun row => row ((g x+g y).2 (primary j false) + (g x+g y).2 (primary j true))) at equal
  have reads := map_member equal ℓ listed
  have labels (copy : Bool) (u : Pos (d j)) (at_x : x.1 (primary j copy) = u) :
      (g x+g y).2 (primary j copy) = difference f j copy a u := by
    have at_shift : position R s (primary j copy) = a := by
      change comparison j a (primary j copy) = a
      cases copy <;> simp [comparison,Pi.add_apply,primary_away]
    change (g x).2 (primary j copy) + (g y).2 (primary j copy) = _
    rw [pure.label,pure.label]
    change (0+f (primary j copy) (x.1 (primary j copy))) +
      (0+f (primary j copy) (x.1 (primary j copy)+position R s (primary j copy))) = _
    rw [at_x,at_shift]
    simp [difference,add_comm]
  have x_first : x.1 (primary j false) = p := by simp [x,Pi.add_apply,primary_away]
  have x_second : x.1 (primary j true) = q := by simp [x,Pi.add_apply,primary_away]
  rw [labels false p x_first,labels true q x_second,map_add] at reads
  have zero : ℓ ((x+y).2 (primary j false)) + ℓ ((x+y).2 (primary j true)) = 0 := by
    change ℓ (0+0) + ℓ (0+0) = 0
    simp
  simpa only [map_add] using reads.symm.trans zero

theorem constant_comparison (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (f : Profiles d r) (pure : Pure g f) (j : Channel) (a : Pos (d j)) (used : a ≠ 0)
    (ℓ : Lab (r j) →ₗ[Bit] Bit) (listed : ℓ ∈ R.comparisonRows j a) (copy : Bool) (p : Pos (d j)) :
    ℓ (difference f j copy a p) = ℓ (difference f j copy a 0) := by
  have equations := QuarticGeometry.independently_constant (fun x => ℓ (difference f j false a x))
    (fun y => ℓ (difference f j true a y)) (comparison_equation R g keeps f pure j a used ℓ listed) 0 0
  cases copy
  · exact equations.1 p
  · exact equations.2 p

end RSGPaper.QuarticComparisonConstraints

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticProfileKernel

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem rows_read (R : Rules d r) (s : Step d) (z : Labels r) :
    rows R s z = (rowMaps R s).map (fun ℓ => ℓ z) := by
  cases s <;> simp [rows,rowMaps,readLabel,markerLabel,List.map_map,Function.comp_def,smul_eq_mul]

theorem pure_labelDifference (f : Profiles d r) (x y : Vertex d r) :
    (pureAut f x + pureAut f y).2 = (x+y).2 + labelDifference x.1 y.1 f := by
  funext i
  change x.2 i+f i (x.1 i)+(y.2 i+f i (y.1 i)) = x.2 i+y.2 i+(f i (x.1 i)+f i (y.1 i))
  abel

theorem pure_matches (R : Rules d r) (f : Profiles d r) (x y : Vertex d r) (s : Step d) :
    Matches R (pureAut f x + pureAut f y) s ↔ Matches R (x+y) s := by
  have same (step : position R s = x.1+y.1) :
      Supported R s (pureAut f x+pureAut f y).2 ↔ Supported R s (x+y).2 := by
    have equal (i : Factor) (zero : position R s i = 0) :
        (pureAut f x+pureAut f y).2 i = (x+y).2 i := by
      rw [pure_labelDifference]
      have at_zero : x.1 i + y.1 i = 0 := (congrFun step i).symm.trans zero
      have same_pos : x.1 i = y.1 i := add_right_cancel (at_zero.trans (QuarticCayley.double (y.1 i)).symm)
      change (x+y).2 i + (f i (x.1 i)+f i (y.1 i)) = _
      rw [same_pos,QuarticCayley.double,add_zero]
    constructor <;> intro every i zero
    · exact (equal i zero).symm.trans (every i zero)
    · exact (equal i zero).trans (every i zero)
  constructor <;> rintro ⟨good,step,supported⟩
  · exact ⟨good,step,(same step).mp supported⟩
  · exact ⟨good,step,(same step).mpr supported⟩

theorem mem_kernel_iff (R : Rules d r) (f : Profiles d r) :
    f ∈ kernel R ↔ pureAut f ∈ colored (palette R) := by
  constructor
  · intro f_mem x y
    change classify R (pureAut f x+pureAut f y) = classify R (x+y)
    apply (classify_color R _ _).mpr
    by_cases edge : ∃ s, Matches R (x+y) s
    · obtain ⟨s,fits⟩ := edge
      have image := (pure_matches R f x y s).mpr fits
      rw [raw_at _ _ _ image,raw_at _ _ _ fits]
      have shifted : y.1 = x.1+position R s := by
        rw [fits.2.1]
        change y.1 = x.1+(x.1+y.1)
        rw [QuarticCayley.cancel_twice]
      have rows_equal : rows R s (pureAut f x+pureAut f y).2 = rows R s (x+y).2 := by
        rw [rows_read,rows_read,pure_labelDifference]
        apply List.map_congr_left
        intro ℓ listed
        rw [map_add,show labelDifference x.1 y.1 f = labelDifference x.1 (x.1+position R s) f from
          congrArg (fun q => labelDifference x.1 q f) shifted]
        have vanishes := f_mem s fits.1 x.1 ℓ listed
        rw [vanishes,add_zero]
      exact congrArg Option.some (Prod.ext rfl rows_equal)
    · have edge_image : ¬ ∃ s, Matches R (pureAut f x+pureAut f y) s := by
        rintro ⟨s,fits⟩
        exact edge ⟨s,(pure_matches R f x y s).mp fits⟩
      rw [rawColor,dif_neg edge_image,rawColor,dif_neg edge]
  · intro preserves s good p ℓ listed
    let x : Vertex d r := (p,0)
    let y : Vertex d r := (p+position R s,0)
    have fits : Matches R (x+y) s := by
      refine ⟨good,(QuarticCayley.cancel_twice p (position R s)).symm,?_⟩
      intro i _
      change (0 : Lab (width r i)) + 0 = 0
      exact add_zero _
    have same := ((classify_color R _ _).mp (by
      show classify R (pureAut f x+pureAut f y) = classify R (x+y)
      exact preserves x y)).symm
    have observed := same_rows R (x+y) (pureAut f x+pureAut f y) s fits same
    rw [rows_read,rows_read,pure_labelDifference] at observed
    have output := map_member observed ℓ listed
    change ℓ (0+0) = ℓ ((0+0)+labelDifference p (p+position R s) f) at output
    simp only [zero_add,map_zero] at output
    exact output.symm

end RSGPaper.QuarticProfileKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCanonicalProfiles

open BooleanMonomials
open CubicGauge
open QuarticRootAction
open QuarticPrimaryLayout
open QuarticGraphSteps (Channel Factor)
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticSliceCoefficients

variable {side : ℕ}

theorem decode_delta (a : Pos (posWidth side)) (f : Profile (posWidth side) (labWidth side)) :
    decode (delta a f) =
      QuarticJointGuards.delta ((layout side).position a) (decode f) := by
  funext x
  change (layout side).label (f ((layout side).position.symm x)+f ((layout side).position.symm x+a)) =
    (layout side).label (f ((layout side).position.symm (x+(layout side).position a))) +
      (layout side).label (f ((layout side).position.symm x))
  rw [map_add,map_add,LinearEquiv.symm_apply_apply]
  exact add_comm _ _

theorem read_decode (f : Profile (posWidth side) (labWidth side)) (x : Pos (posWidth side)) :
    decode f ((layout side).position x) = (layout side).label (f x) := by
  simp [decode]

end RSGPaper.QuarticCanonicalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticLocalProfiles

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticGuardRows
open QuarticSecondCorrection

variable {side : ℕ}

theorem delta_zero_dir {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B] (f : A → B) (x : A) :
    QuarticJointGuards.delta 0 f x = 0 := by
  simp [QuarticJointGuards.delta,QuarticCayley.double]

theorem project_delta {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module Bit B] [Module Bit C]
    (L : B →ₗ[Bit] C) (f : A → B) (a x : A) :
    QuarticJointGuards.delta a (L ∘ f) x = L (QuarticJointGuards.delta a f x) :=
  (L.map_add (f (x+a)) (f x)).symm

end RSGPaper.QuarticLocalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticCanonicalResidual

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticLocalProfiles
open QuarticDifferenceDegree
open QuarticProjectedData
open QuarticDataTensor
open QuarticGraphSteps (Channel Factor)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem data_fourth (p : Coefficients (dataWidth side)) (bound : HomogeneousBound p)
    (a b c d x : Position side) :
    Δ a (Δ b (Δ c (Δ d (QuarticCanonicalData.profile p)))) x = 0 := by
  funext i
  have degree : Kills 4 (fun y => gradient p (read side y) i) :=
    kills_precompose 4 (coordinate (gradient p) i) (read side) (coordinate_degree p bound i)
  exact congrFun (degree d c b a) x

end RSGPaper.QuarticCanonicalResidual

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticGuardTable

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticCanonicalProfiles
open QuarticFirstPolar
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis)
open QuarticProjectedData
open QuarticGraphSteps (Channel)

variable {side : ℕ}

theorem listed (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (dir : Pos (posWidth side)) (r : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit) :
    r ∈ guardRows clauses channel copy dir ↔
      ∃ n : NativeRow side, Request clauses channel copy ((layout side).position dir) n ∧ package n = r := by
  classical
  simp [guardRows]

end RSGPaper.QuarticGuardTable

end

section

set_option autoImplicit false
set_option maxHeartbeats 1760000

noncomputable section

namespace RSGPaper.QuarticGuardLaws

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps (Channel Vertex primary marker width primaryGeometry)
open QuarticRootAction (Profiles Pure)
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def HoldsZero (clauses : List (Clause side)) (j : Channel) (copy : Bool) (f : Position side → Label side) : Prop :=
  ∀ a ≠ 0, ∀ r : NativeRow side, Request clauses j copy a r → r.2 = 0 → ∀ x, r.1 (Δ a f x) = 0

theorem homogeneous_guards (clauses : List (Clause side))
    (f : Profiles (fun _ => posWidth side) (fun _ => labWidth side))
    (keeps : pureAut f ∈ ColorRemovalAction.colored (QuarticPalette.palette (rules clauses)))
    (j : Channel) (copy : Bool) :
    HoldsZero clauses j copy (decode (f (primary j copy))) := by
  let R := rules clauses
  have profile_mem := (mem_kernel_iff R f).mpr keeps
  intro dir nonzero n requested target x
  let A := (layout side).position
  let rawDir := A.symm dir
  let rawX := A.symm x
  have raw_nonzero : rawDir ≠ 0 := by
    intro eq
    exact nonzero (A.symm.injective (eq.trans (map_zero A.symm).symm))
  let s : QuarticGraphColors.Step (fun _ => posWidth side) := .guard j copy rawDir
  let p := primaryGeometry (d := fun _ => posWidth side) j copy rawX
  have raw_row : package n ∈ R.guardRows j copy rawDir := by
    apply (listed clauses j copy rawDir (package n)).mpr
    refine ⟨n,?_,rfl⟩
    change Request clauses j copy (A (A.symm dir)) n
    rw [LinearEquiv.apply_symm_apply]
    exact requested
  have seen := profile_mem s raw_nonzero p
    ((package n).1.comp (readLabel (primary j copy))+(package n).2 • markerLabel (fun _ => labWidth side))
    (List.mem_map.mpr ⟨package n,raw_row,rfl⟩)
  change (package n).1 (labelDifference p (p+QuarticGraphColors.position R s) f (primary j copy))+
    n.2 * labelDifference p (p+QuarticGraphColors.position R s) f marker (0 : Fin 1) = 0 at seen
  rw [target,zero_mul,add_zero] at seen
  have shift : QuarticGraphColors.position R s (primary j copy) = rawDir := by
    simp [s,R,QuarticGraphColors.position,QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply]
  change (package n).1
    (f (primary j copy) (p (primary j copy))+
      f (primary j copy) (p (primary j copy)+QuarticGraphColors.position R s (primary j copy))) = 0 at seen
  rw [shift,show p (primary j copy) = rawX from QuarticGraphSteps.primary_at _ _ _] at seen
  have decoded := congrFun (decode_delta rawDir (f (primary j copy))) (A rawX)
  change decode (delta rawDir (f (primary j copy))) (A rawX) =
    Δ (A rawDir) (decode (f (primary j copy))) (A rawX) at decoded
  rw [read_decode,show A rawDir = dir from A.apply_symm_apply dir,
    show A rawX = x from A.apply_symm_apply x] at decoded
  rw [← decoded]
  exact seen

end RSGPaper.QuarticGuardLaws

end

section

set_option autoImplicit false
set_option maxHeartbeats 1820000

noncomputable section

namespace RSGPaper.QuarticNormalizeGuards

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardLaws
open QuarticProjectedData
open QuarticFirstPolar
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticGraphSteps (Channel)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def dataProfile (f : Position side → Label side) : Position side → Data side := fun x => (f x).1
def first (f : Position side → Label side) : Position side → Position side := fun x => (f x).2.1

private theorem e_nonzero {n : ℕ} (i : Fin n) : e i ≠ 0 := by
  intro h
  have same := congrFun h i
  simp [indicator] at same

private theorem pair_nonzero {n : ℕ} (i j : Fin n) (distinct : i ≠ j) : e i+e j ≠ 0 := by
  intro h
  have same := congrFun h i
  simp [indicator,distinct] at same

theorem data_constraints_zero (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (f : Position side → Label side) (holds : HoldsZero clauses j copy f) :
    QuarticProjectedData.Rules side (dataProfile f) := by
  constructor
  · intro t zero x
    by_cases no : t = 0
    · subst t
      exact QuarticLocalProfiles.delta_zero_dir _ _
    · funext i
      exact holds t no _ (.outsideData t zero i) rfl x
  · intro i j same x
    have nonzero : lift side (e j) ≠ 0 := by
      intro eq
      have lifted := congrArg (read side) eq
      rw [lift_at,map_zero] at lifted
      exact e_nonzero j lifted
    exact holds _ nonzero _ (.withinGroup i j same) rfl x
  · intro i j different x
    have nonzero : lift side (e i+e j) ≠ 0 := by
      intro eq
      have lifted := congrArg (read side) eq
      rw [lift_at,map_zero] at lifted
      exact pair_nonzero i j different lifted
    have equation := holds _ nonzero _ (.mixedData i j different) rfl x
    change dotLinear (e i+e j) (Δ (lift side (e i+e j)) (dataProfile f) x) = 0 at equation
    rwa [dotLinear_read] at equation

end RSGPaper.QuarticNormalizeGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticQuadraticProfiles

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open ColorRemovalAction
open QuarticRootAction
open QuarticComparisonConstraints
open QuarticPrimaryLayout
open QuarticGaugeCoordinates
open QuarticDirectionSpan
open QuarticFirstPolar

variable {d r : Channel → ℕ} {data m : ℕ}

def quadraticProjection {ld lr : ℕ} (L : Layout ld lr data m) (which : Bool) : Lab lr →ₗ[Bit] Position m :=
  (if which then q₂ data m else q₁ data m).comp L.label.toLinearMap

def native {j : Channel} (L : Layout (d j) (r j) data m) (f : Profiles d r)
    (copy which : Bool) (p : Position m) : Position m :=
  quadraticProjection L which (f (primary j copy) (L.position.symm p))

theorem constant_scalar (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (f : Profiles d r) (pure : Pure g f) (j : Channel) (L : Layout (d j) (r j) data m)
    (usesRows : ∀ a, R.comparisonRows j a = comparisonRows L a) (copy which : Bool) (a p : Position m) :
    scalarNative a (native L f copy which) p = scalarNative a (native L f copy which) 0 := by
  by_cases zero : a = 0
  · subst a
    simp [scalarNative,pairing,CubicGauge.dot]
  · let raw := L.position.symm a
    have used : raw ≠ 0 := by
      intro h
      exact zero (L.position.symm.injective (h.trans (map_zero L.position.symm).symm))
    have listed : quadraticRow L a which ∈ R.comparisonRows j raw := by
      rw [usesRows]
      have position : L.position raw = a := L.position.apply_symm_apply a
      cases which <;> simp [comparisonRows, position]
    have equations := constant_comparison R g keeps f pure j raw used (quadraticRow L a which) listed
      copy (L.position.symm p)
    change pairing a (quadraticProjection L which (difference f j copy raw (L.position.symm p))) =
      pairing a (quadraticProjection L which (difference f j copy raw 0)) at equations
    unfold scalarNative native
    rw [map_add L.position.symm, map_add L.position.symm, map_zero L.position.symm]
    simpa only [difference,map_add,raw] using equations

theorem cubic_affine_profile (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (f : Profiles d r) (pure : Pure g f) (j : Channel) (L : Layout (d j) (r j) data m)
    (usesRows : ∀ a, R.comparisonRows j a = comparisonRows L a) (copy which : Bool) :
    ∃ (c : BooleanMonomials.Coefficients (dimension m))
      (A : BooleanMonomials.Cube (dimension m) →ₗ[Bit] BooleanMonomials.Cube (dimension m))
      (b : BooleanMonomials.Cube (dimension m)),
      CubicGauge.Cubic c ∧ ∀ x, coordinates m (native L f copy which x) =
        CubicGauge.gradient c (coordinates m x) + A (coordinates m x) + b :=
  cubic_of_constant_comparisons (native L f copy which) (constant_scalar R g keeps f pure j L usesRows copy which)

end RSGPaper.QuarticQuadraticProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticProfileDegree

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticDifferenceDegree
open QuarticGuardTable
open QuarticNormalizeGuards
open QuarticProjectedData
open QuarticGraphSteps (Channel primary Factor)
open QuarticRootAction
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem quadratic_fourth (f : Position side → Position side)
    (c : Coefficients (QuarticGaugeCoordinates.dimension (firstWidth side)))
    (A : Cube (QuarticGaugeCoordinates.dimension (firstWidth side)) →ₗ[Bit]
      Cube (QuarticGaugeCoordinates.dimension (firstWidth side)))
    (origin : Cube (QuarticGaugeCoordinates.dimension (firstWidth side))) (hom : Cubic c)
    (shape : ∀ x, QuarticGaugeCoordinates.coordinates (firstWidth side) (f x) =
      gradient c (QuarticGaugeCoordinates.coordinates (firstWidth side) x) +
        A (QuarticGaugeCoordinates.coordinates (firstWidth side) x) + origin)
    (a b d e x : Position side) : Δ a (Δ b (Δ d (Δ e f))) x = 0 := by
  let C := QuarticGaugeCoordinates.coordinates (firstWidth side)
  apply C.injective
  rw [map_zero]
  funext i
  let ℓ := (LinearMap.proj i).comp C.toLinearMap
  let h := fun y => gradient c y i + A y i + origin i
  have degree : Kills 4 h := by
    have first : Kills 3 (fun y => gradient c y i) :=
      kills_gradient c 2 (fun S great => hom S (ne_of_gt great)) i
    have linear : Kills 2 (fun y => A y i) := kills_linear ((LinearMap.proj i).comp A)
    have constant : Kills 1 (fun _ : Cube (QuarticGaugeCoordinates.dimension (firstWidth side)) => origin i) :=
      kills_constant (origin i)
    exact kills_add _ _ _ (kills_add _ _ _ (kills_mono 3 4 (by decide) _ first)
      (kills_mono 2 4 (by decide) _ linear)) (kills_mono 1 4 (by decide) _ constant)
  have representation : ℓ ∘ f = h ∘ C := by
    funext y
    exact congrFun (shape y) i
  have native : Kills 4 (ℓ ∘ f) := by
    rw [representation]
    exact kills_precompose 4 h C.toLinearMap degree
  have at_x := congrFun (native e d b a) x
  have pass (q : Position side → Position side) (t : Position side) :
      Δ t (ℓ ∘ q) = ℓ ∘ Δ t q := funext (QuarticLocalProfiles.project_delta ℓ q t)
  change Δ a (Δ b (Δ d (Δ e (ℓ ∘ f)))) x = 0 at at_x
  simp only [pass] at at_x
  exact at_x

theorem primary_fourth (clauses : List (Clause side))
    (f : Profiles (fun _ => posWidth side) (fun _ => labWidth side))
    (keeps : pureAut f ∈ ColorRemovalAction.colored (QuarticPalette.palette (rules clauses)))
    (j : Channel) (copy : Bool) (a b c d : Pos (posWidth side)) :
    delta a (delta b (delta c (delta d (f (primary j copy))))) = 0 := by
  let R := rules clauses
  let A := (layout side).position
  let h := f (primary j copy)
  let g := decode h
  have base : QuarticProjectedData.Rules side (dataProfile g) :=
    data_constraints_zero clauses j copy g (QuarticGuardLaws.homogeneous_guards clauses f keeps j copy)
  obtain ⟨p,as_data,_,degree⟩ := QuarticProjectedData.potential side (dataProfile g) base
  have is_pure : Pure (pureAut f) f := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have quads (which : Bool) := QuarticQuadraticProfiles.cubic_affine_profile R (pureAut f) keeps f is_pure j
    (layout side) (fun _ => rfl) copy which
  obtain ⟨c₁,L₁,o₁,term₁,shape₁⟩ := quads false
  obtain ⟨c₂,L₂,o₂,term₂,shape₂⟩ := quads true
  funext x
  apply (layout side).label.injective
  rw [Pi.zero_apply,map_zero]
  have result := congrFun (decode_delta a (delta b (delta c (delta d h)))) (A x)
  rw [read_decode] at result
  simp only [decode_delta] at result
  rw [result]
  apply Prod.ext
  · change Δ (A a) (Δ (A b) (Δ (A c) (Δ (A d) (dataProfile g)))) (A x) = 0
    have eq : dataProfile g = QuarticCanonicalData.profile p := funext as_data
    rw [eq]
    exact QuarticCanonicalResidual.data_fourth p degree _ _ _ _ _
  · apply Prod.ext
    · change Δ (A a) (Δ (A b) (Δ (A c) (Δ (A d) (first g)))) (A x) = 0
      exact quadratic_fourth (first g) c₁ L₁ o₁ term₁ shape₁ _ _ _ _ _
    · change Δ (A a) (Δ (A b) (Δ (A c) (Δ (A d) (second g)))) (A x) = 0
      exact quadratic_fourth (second g) c₂ L₂ o₂ term₂ shape₂ _ _ _ _ _

end RSGPaper.QuarticProfileDegree

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side))
  (f :
    RSGPaper.QuarticRootAction.Profiles (fun x => RSGPaper.QuarticCanonicalProfiles.posWidth side) fun x =>
      RSGPaper.QuarticCanonicalProfiles.labWidth side),
  RSGPaper.QuarticProfileKernel.pureAut f ∈
      RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses)) →
    ∀ (j : RSGPaper.QuarticGraphSteps.Channel) (copy : Bool)
      (a b c d : RSGPaper.Pos (RSGPaper.QuarticCanonicalProfiles.posWidth side)),
      (RSGPaper.delta a)
          ((RSGPaper.delta b)
            ((RSGPaper.delta c) ((RSGPaper.delta d) (f (RSGPaper.QuarticGraphSteps.primary j copy))))) =
        0 := RSGPaper.QuarticProfileDegree.primary_fourth
#print axioms solution
