-- Prove2me | solution 1 for RSGPaper.QuarticGraphReduction.full_iff
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:09:08.257668+00:00
-- url     : https://prove2.me/submissions/3bee6748-cc3f-45d2-bb6c-049ad0113bc1

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_97.hex_b8.Thm_RSGPaper_QuarticAssignmentRead_reads_assignment
import Theorems.hex_4e.hex_a1.Thm_RSGPaper_QuarticCancellation_can_cancel
import Theorems.hex_33.hex_38.Thm_RSGPaper_QuarticCanonicalGuards_raw_equation
import Theorems.hex_87.hex_8d.Thm_RSGPaper_QuarticContractedHyperplane_membership
import Theorems.hex_f8.hex_fd.Thm_RSGPaper_QuarticNormalizationData_all_data_constants
import Theorems.hex_79.hex_1f.Thm_RSGPaper_QuarticNormalizeGuards_normalizes
import Theorems.hex_1b.hex_97.Thm_RSGPaper_QuarticSufficiency_epsilon_from_edge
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
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion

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

theorem coefficient_flip (f : Cube k → Bit) (j : Fin k) :
    coefficients (fun x => f (flip j x) + f x) = derivative j (coefficients f) := by
  apply eval_injective k
  funext x
  rw [eval_coefficients, derivative_eval, eval_coefficients]

end RSGPaper.BooleanMonomials

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalRigidity

open RSGRecognition

variable {t : ℕ}

theorem cancel_twice (u v : Pos t) : u + (u + v) = v := by rw [← add_assoc, add_self, zero_add]

end RSGPaper.ColorRemovalRigidity

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.ColorRemovalWitnesses

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (H : Subgroup (Equiv.Perm U)) (coloredH : H ≤ colored B)

theorem colored_base : colored B ≤ GraphAut (baseGraph B) := by
  intro g preserves u v
  change (∃ i, B.color (g u) (g v) = some i) ↔ ∃ i, B.color u v = some i
  rw [preserves u v]

end RSGPaper.ColorRemovalWitnesses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.ColorRemovalWitnesses

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {V : Type}

theorem valid_swap (G : SimpleGraph V) {u v : V} (adj : G.Adj u v)
    (f : GraphAut G) (square : f*f = 1) (forward : f.val u = v) (backward : f.val v = u) :
    ValidAt G (.inr ⟨s(u,v),adj⟩) f := by
  refine ⟨square, ?_, ?_⟩
  · intro identity
    have same := congrArg (fun h : GraphAut G => h.val u) identity
    exact (G.ne_of_adj adj) (same.symm.trans forward)
  · intro a b pair
    rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨forward,backward⟩
    · exact ⟨backward,forward⟩

theorem setwise (G : SimpleGraph V) {u v : V} (adj : G.Adj u v) (g : GraphAut G)
    (h : edgeImage G g ⟨s(u,v),adj⟩ = ⟨s(u,v),adj⟩) :
    (g.val u = u ∧ g.val v = v) ∨ (g.val u = v ∧ g.val v = u) :=
  Sym2.eq_iff.mp (congrArg Subtype.val h)

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (H : Subgroup (Equiv.Perm U)) (coloredH : H ≤ colored B)

end RSGPaper.ColorRemovalWitnesses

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

def monomialGradient (T : Finset (Fin k)) (x : Cube k) : Cube k :=
  fun i => if i ∈ T then monomial (T.erase i) x else 0

theorem gradient_sum (c : Coefficients k) :
    gradient c = ∑ T : Finset (Fin k), c T • monomialGradient T := by
  classical
  funext x i
  rw [gradient, derivative_eval, eval_flip_formula]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialGradient, mul_ite, mul_zero]

def scalarLinear (a x : Cube k) : (Cube k → Cube k) →ₗ[Bit] Bit :=
  (dotLinear a).comp ((LinearMap.proj (R := Bit) (φ := fun _ : Cube k => Cube k) (x+a)) +
    LinearMap.proj x)

theorem scalarLinear_read (a x : Cube k) (f : Cube k → Cube k) :
    scalarLinear a x f = scalar a f x := by
  simp [scalarLinear, scalar, dotLinear_read]

private theorem monomial_offset (T : Finset (Fin k)) (size : T.card = 3) (a x : Cube k) :
    scalar a (monomialGradient T) x = monomial T a := by
  obtain ⟨i,j,l,ij,il,jl,rfl⟩ := Finset.card_eq_three.mp size
  have J : j ∉ ({l} : Finset (Fin k)) := by simpa
  have I : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
  have eraseI : ({i,j,l} : Finset (Fin k)).erase i = {j,l} := Finset.erase_insert I
  have eraseJ : ({i,j,l} : Finset (Fin k)).erase j = {i,l} := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨ij,Or.inl rfl⟩
      · exact ⟨Ne.symm jl,Or.inr (Or.inr rfl)⟩
  have eraseL : ({i,j,l} : Finset (Fin k)).erase l = {i,j} := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨il,Or.inl rfl⟩
      · exact ⟨jl,Or.inr (Or.inl rfl)⟩
  have mi (y : Cube k) : monomialGradient {i,j,l} y i = y j * y l := by
    simp [monomialGradient, eraseI, monomial, Finset.prod_insert J]
  have notIL : i ∉ ({l} : Finset (Fin k)) := by simpa
  have notIJ : i ∉ ({j} : Finset (Fin k)) := by simpa
  have mj (y : Cube k) : monomialGradient {i,j,l} y j = y i * y l := by
    simp [monomialGradient, eraseJ, monomial, Finset.prod_insert notIL]
  have ml (y : Cube k) : monomialGradient {i,j,l} y l = y i * y j := by
    simp [monomialGradient, eraseL, monomial, Finset.prod_insert notIJ]
  unfold scalar dot
  have outside (v : Fin k) (_ : v ∈ Finset.univ) (out : v ∉ ({i,j,l} : Finset (Fin k))) :
      a v * ((monomialGradient {i,j,l} (x+a) + monomialGradient {i,j,l} x) v) = 0 := by
    simp [monomialGradient, out]
  rw [← Finset.sum_subset (Finset.subset_univ _) outside]
  rw [Finset.sum_insert I, Finset.sum_insert J, Finset.sum_singleton]
  rw [monomial, Finset.prod_insert I, Finset.prod_insert J, Finset.prod_singleton]
  simp only [Pi.add_apply, mi, mj, ml]
  calc
    _ = a i * (a j * a l) + (a i*a j*a l + a i*a j*a l) +
        (a i*a j*x l + a i*a j*x l) + (a i*a l*x j + a i*a l*x j) +
        (a j*a l*x i + a j*a l*x i) +
        (a i*x j*x l + a i*x j*x l) + (a j*x i*x l + a j*x i*x l) +
        (a l*x i*x j + a l*x i*x j) := by ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

theorem gradient_offset (c : Coefficients k) (homogeneous : Cubic c) (a x : Cube k) :
    scalar a (gradient c) x = eval c a := by
  rw [← scalarLinear_read, gradient_sum, map_sum, eval]
  apply Finset.sum_congr rfl
  intro T _
  rw [map_smul, smul_eq_mul, scalarLinear_read]
  by_cases size : T.card = 3
  · rw [monomial_offset T size]
  · rw [homogeneous T size, zero_mul, zero_mul]

theorem affine_offset (A : Cube k →ₗ[Bit] Cube k) (b a x : Cube k) :
    scalar a (fun y => A y + b) x = dot a (A a) := by
  simp only [scalar, map_add]
  congr 1
  have twice (v : Cube k) : v+v = 0 := by
    funext i
    exact CharTwo.add_self_eq_zero (v i)
  calc
    _ = A a + (A x + A x) + (b+b) := by abel
    _ = _ := by rw [twice, twice, add_zero, add_zero]

theorem offset_of_cubic_affine (c : Coefficients k) (homogeneous : Cubic c)
    (A : Cube k →ₗ[Bit] Cube k) (b a x : Cube k) :
    scalar a (fun y => gradient c y + A y + b) x = eval c a + dot a (A a) := by
  have eq : (fun y => gradient c y + A y + b) = gradient c + fun y => A y + b := by
    funext y
    exact add_assoc _ _ _
  rw [eq, ← scalarLinear_read, map_add, scalarLinear_read, scalarLinear_read,
    gradient_offset c homogeneous, affine_offset]

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticDirectionSpan

open BooleanMonomials
open CubicGauge

variable {m : ℕ}

private theorem dot_comm (x y : Cube m) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem other (enough : 2 ≤ m) (j : Fin m) : ∃ i : Fin m, i ≠ j := by
  by_cases first : j.val = 0
  · exact ⟨⟨1,by omega⟩,fun same => by have h := congrArg Fin.val same; change 1 = j.val at h; omega⟩
  · exact ⟨⟨0,by omega⟩,fun same => first (congrArg Fin.val same).symm⟩

private theorem coordinate_sum (x : Cube m) : ∑ i, x i • e i = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [indicator]
  · intro i _ ne
    simp [indicator,Ne.symm ne]
  · simp

private def leftIn (m : ℕ) : Cube m →ₗ[Bit] Position m := LinearMap.inl _ _ _
private def rightIn (m : ℕ) : Cube m →ₗ[Bit] Position m :=
  (LinearMap.inr Bit (Cube m) (Cube m × Bit)).comp (LinearMap.inl Bit (Cube m) Bit)

theorem geometry_span (enough : 2 ≤ m) : Submodule.span Bit (geometry (m := m)) = ⊤ := by
  let S : Submodule Bit (Position m) := Submodule.span Bit geometry
  have diagonal (i : Fin m) : ((e i,e i,1) : Position m) ∈ S := by
    apply Submodule.subset_span
    change (1 : Bit) = 1 ∧ dot (e i) (e i) = 1
    rw [dot_single]
    simp [indicator]
  have leftStep (j : Fin m) : ((e j,0,0) : Position m) ∈ S := by
    obtain ⟨i,ne⟩ := other enough j
    have shifted : ((e i+e j,e i,1) : Position m) ∈ S := by
      apply Submodule.subset_span
      change (1 : Bit) = 1 ∧ dot (e i+e j) (e i) = 1
      rw [dot_comm, dot_single]
      simp [indicator,ne]
    have combined := S.add_mem (diagonal i) shifted
    have eq : ((e i,e i,1) : Position m) + (e i+e j,e i,1) = (e j,0,0) := by
      change (e i+(e i+e j), e i+e i, (1 : Bit)+1) = _
      rw [ColorRemovalRigidity.cancel_twice,ColorRemovalRigidity.add_self]
      rfl
    exact eq ▸ combined
  have rightStep (j : Fin m) : ((0,e j,0) : Position m) ∈ S := by
    obtain ⟨i,ne⟩ := other enough j
    have shifted : ((e i,e i+e j,1) : Position m) ∈ S := by
      apply Submodule.subset_span
      change (1 : Bit) = 1 ∧ dot (e i) (e i+e j) = 1
      rw [dot_single]
      simp [indicator,ne]
    have combined := S.add_mem (diagonal i) shifted
    have eq : ((e i,e i,1) : Position m) + (e i,e i+e j,1) = (0,e j,0) := by
      change (e i+e i,e i+(e i+e j),(1 : Bit)+1) = _
      rw [ColorRemovalRigidity.cancel_twice,ColorRemovalRigidity.add_self]
      rfl
    exact eq ▸ combined
  have leftAll (u : Cube m) : ((u,0,0) : Position m) ∈ S := by
    have eq : leftIn m u = ∑ i, u i • leftIn m (e i) := by
      calc
        _ = leftIn m (∑ i, u i • e i) := congrArg (leftIn m) (coordinate_sum u).symm
        _ = _ := by simp only [map_sum,map_smul]
    change leftIn m u ∈ S
    rw [eq]
    exact Submodule.sum_mem S (fun j _ => S.smul_mem _ (leftStep j))
  have rightAll (v : Cube m) : ((0,v,0) : Position m) ∈ S := by
    have eq : rightIn m v = ∑ i, v i • rightIn m (e i) := by
      calc
        _ = rightIn m (∑ i, v i • e i) := congrArg (rightIn m) (coordinate_sum v).symm
        _ = _ := by simp only [map_sum,map_smul]
    change rightIn m v ∈ S
    rw [eq]
    exact Submodule.sum_mem S (fun j _ => S.smul_mem _ (rightStep j))
  let i : Fin m := ⟨0,by omega⟩
  have wOne : ((0,0,1) : Position m) ∈ S := by
    have h := S.add_mem (S.add_mem (diagonal i) (leftStep i)) (rightStep i)
    have eq : ((e i,e i,1) : Position m) + (e i,0,0) + (0,e i,0) = (0,0,1) := by
      change (e i+e i+0,e i+0+e i,(1 : Bit)+0+0) = _
      simp only [add_zero,ColorRemovalRigidity.add_self]
    exact eq ▸ h
  apply top_unique
  rintro ⟨u,v,w⟩ _
  have mem := S.add_mem (S.add_mem (leftAll u) (rightAll v)) (S.smul_mem w wOne)
  have eq : ((u,0,0) : Position m) + (0,v,0) + w • ((0,0,1) : Position m) = (u,v,w) := by
    change (u+0+w•0,0+v+w•0,(0 : Bit)+0+w•(1 : Bit)) = _
    simp [smul_eq_mul]
  exact eq ▸ mem

end RSGPaper.QuarticDirectionSpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace RSGPaper.QuarticCayley

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalAction

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable {c : ℕ}

theorem translation_preserves (classify : V → Option (Fin c)) (loopless : classify 0 = none)
    (a : V) : translation a ∈ colored (palette classify loopless) := by
  intro u v
  change classify ((a+u)+(a+v)) = classify (u+v)
  congr 1
  calc
    _ = (a+a)+(u+v) := by abel
    _ = _ := by rw [double,zero_add]

end RSGPaper.QuarticCayley

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem kernel_of_high_bit (a b : Position m) (high : a.2.2 = 1) :
    polar a b = 0 ↔ b = 0 ∨ b = a := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change s = 1 at high
  subst s
  constructor
  · intro zero
    have vEq : y + t•v = 0 := by
      have h := congrArg Prod.fst zero
      change (1 : Bit)•y + t•v = 0 at h
      simpa only [one_smul] using h
    have uEq : x + t•u = 0 := by
      have h := congrArg (fun w : Position m => w.2.1) zero
      change (1 : Bit)•x + t•u = 0 at h
      simpa only [one_smul] using h
    have first : y = t•v := add_right_cancel (vEq.trans (QuarticCayley.double (t•v)).symm)
    have second : x = t•u := add_right_cancel (uEq.trans (QuarticCayley.double (t•u)).symm)
    have scalar : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
    rcases scalar t with rfl | rfl
    · left
      simp only [zero_smul] at first second
      rw [first,second]
      rfl
    · right
      simp only [one_smul] at first second
      rw [first,second]
  · rintro (eq | eq)
    · have xy : x = 0 ∧ y = 0 ∧ t = 0 := Prod.mk.inj eq |> fun h => ⟨h.1,(Prod.mk.inj h.2).1,(Prod.mk.inj h.2).2⟩
      obtain ⟨rfl,rfl,rfl⟩ := xy
      simp [polar,dot]
    · obtain ⟨rfl,remaining⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj remaining
      simp [polar, QuarticCayley.double]

theorem clause_offset (M : Cube m →ₗ[Bit] Cube m) (u : Cube m) :
    profile M (u,0,1) = polar (u,0,1) (u+M u,0,0) := by
  change (1•(0 : Cube m)+M 0,1•u+M u,dot u 0+0) =
    (1•(0 : Cube m)+0•0,1•(u+M u)+0•u,dot u 0+dot (u+M u) 0)
  simp [dot]

theorem geometry_offset (M : Cube m →ₗ[Bit] Cube m)
    (symmetric : ∀ u v, dot u (M v) = dot v (M u)) (a : Position m) (geom : a ∈ geometry) :
    pairing a (profile M a) = 1 := by
  rcases a with ⟨u,v,w⟩
  have hi : w=1 := geom.1
  have dotOne : dot u v = 1 := geom.2
  subst w
  change dot u (1•v+M v)+dot v (1•u+M u)+1*(dot u v+0) = 1
  simp only [one_smul,one_mul,add_zero,dot_right_add,dot_swap v u,← symmetric u v]
  calc
    _ = dot u v+(dot u v+dot u v)+(dot u (M v)+dot u (M v)) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero,dotOne]

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardRows

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

variable {m : ℕ}

theorem explicit_row_read (a : Position m) (high : a.2.2 = 1)
    (θ : Position m →ₗ[Bit] Bit) (alternating : θ a = 0) (x : Position m) :
    explicitRow θ (polar a x) = θ x := by
  have swap : swapClear (polar a x) = x+x.2.2 • a := by
    change (a.2.2•x.1+x.2.2•a.1,a.2.2•x.2.1+x.2.2•a.2.1,(0 : Bit)) =
      (x.1+x.2.2•a.1,x.2.1+x.2.2•a.2.1,x.2.2+x.2.2*a.2.2)
    rw [high,one_smul,one_smul,mul_one,QuarticCayley.double]
  change θ (swapClear (polar a x)) = θ x
  rw [swap,map_add,map_smul,alternating,smul_zero,add_zero]

end RSGPaper.QuarticGuardRows

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticJointGuards

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem delta_zero (a : A) (f : A → B) (origin : f 0 = 0) : delta a f 0 = f a := by
  simp [delta,origin]

theorem delta_period (a : A) (f : A → B) (x : A) : delta a f (x+a) = delta a f x := by
  rw [delta,delta,add_assoc,QuarticCayley.double,add_zero,add_comm]

theorem linear_part_alternating (a : A) (f : A → B) (ℓ : B →ₗ[Bit] Bit)
    (c : Bit) (θ : A →ₗ[Bit] Bit) (affine : ∀ x, ℓ (delta a f x) = c + θ x) : θ a = 0 := by
  have same := congrArg ℓ (delta_period a f 0)
  rw [zero_add,affine a,affine 0,map_zero] at same
  exact add_left_cancel same

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticAffineDifference

open BooleanMonomials
open QuarticJointGuards

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem adding (f g : A → B) (a x : A) :
    QuarticJointGuards.delta a (f+g) x = QuarticJointGuards.delta a f x + QuarticJointGuards.delta a g x := by
  simp only [QuarticJointGuards.delta,Pi.add_apply]
  abel

end RSGPaper.QuarticAffineDifference

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticFirstCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {m : ℕ}

@[simp] theorem pairing_u (i : Fin m) (x : Position m) : pairing (uAxis i) x = x.1 i := by
  change dot (e i) x.1 + dot 0 x.2.1 + 0 * x.2.2 = x.1 i
  rw [dot_single]
  simp [dot]

@[simp] theorem pairing_v (i : Fin m) (x : Position m) : pairing (vAxis i) x = x.2.1 i := by
  change dot 0 x.1 + dot (e i) x.2.1 + 0 * x.2.2 = x.2.1 i
  rw [dot_single]
  simp [dot]

@[simp] theorem pairing_w (x : Position m) : pairing (wAxis m) x = x.2.2 := by
  simp [wAxis,pairing,dot]

end RSGPaper.QuarticFirstCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticDerivatives

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

theorem read_delta (a : Pos d) (f : Profile d r) (p : Pos d) (i : Fin r) :
    delta a f p i = f p i + f (p+a) i := rfl

theorem double_zero (g : Profile d r) : g+g = 0 := by
  funext p
  exact add_self (g p)

theorem delta_zero_direction (f : Profile d r) : delta (0 : Pos d) f = 0 := by
  funext p i
  rw [read_delta,add_zero]
  exact congrFun (add_self (f p)) i

theorem delta_join (a b : Pos d) (f : Profile d r) :
    delta (a+b) f = delta a f + delta b f + delta a (delta b f) := by
  funext p i
  simp only [Pi.add_apply,read_delta,add_assoc]
  have twice : ∀ b : ZMod 2, b+b = 0 := by decide
  calc
    _ = f p i + f (p+(a+b)) i + (f p i+f p i) +
        (f (p+a) i+f (p+a) i) + (f (p+b) i+f (p+b) i) := by
      simp only [twice,add_zero]
    _ = _ := by abel

def firstReduction (f : Profile d r) (D : Submodule (ZMod 2) (Profile d r))
    (includes : secondSpan f ≤ D) : Submodule (ZMod 2) (Profile d r) where
  carrier := {g | ∃ a : Pos d, g + delta a f ∈ D}
  zero_mem' := by
    refine ⟨0,?_⟩
    simp only [zero_add,delta_zero_direction,Submodule.zero_mem]
  add_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    rw [delta_join]
    have add : (g+h) + (delta a f + delta b f + delta a (delta b f)) =
        (g+delta a f) + (h+delta b f) + delta a (delta b f) := by abel
    rw [add]
    exact D.add_mem (D.add_mem ha hb) (includes (Submodule.subset_span ⟨(a,b),rfl⟩))
  smul_mem' := by
    intro c g h
    have binary : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
    rcases binary c with rfl | rfl
    · refine ⟨0,?_⟩
      simp only [zero_smul,zero_add,delta_zero_direction,Submodule.zero_mem]
    · simpa only [one_smul] using h

theorem first_in_reduction (f : Profile d r) (D : Submodule (ZMod 2) (Profile d r))
    (includes : secondSpan f ≤ D) (a : Pos d) : delta a f ∈ firstReduction f D includes := by
  refine ⟨a,?_⟩
  rw [double_zero]
  exact D.zero_mem

end RSGPaper.QuarticDerivatives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNormalizeProfile

open RSGRecognition
open QuarticDerivatives
open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

theorem centered_delta {d r : ℕ} (f : Profile d r) (a c x : Pos d) :
    delta a (centered f c) x = delta a f (x+c) := by
  funext j
  simp only [read_delta, centered, Pi.add_apply, add_assoc x a c, add_assoc x c a,
    add_comm a c]
  calc
    _ = f (x+c) j + f (x+(c+a)) j + (f c j+f c j) := by abel
    _ = _ := by rw [QuarticCayley.double,add_zero]

variable {k : ℕ}

end RSGPaper.QuarticNormalizeProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticFirstGuardRows

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection

variable {m : ℕ}

theorem polar_u (i : Fin m) (x : Position m) : polar (uAxis i) x = (0,x.2.2 • e i,x.2.1 i) := by
  change ((0 : Bit) • x.2.1 + x.2.2 • 0,(0 : Bit) • x.1 + x.2.2 • e i,
    dot (e i) x.2.1 + dot x.1 0) = _
  rw [dot_single]
  simp [dot]

theorem polar_w (x : Position m) : polar (wAxis m) x = (x.2.1,x.1,0) := by
  simp [polar,wAxis,dot]

end RSGPaper.QuarticFirstGuardRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticFactors

variable {I : Type} {A : I → Type}

def Fiber (j : I) (x y : ∀ i, A i) : Prop := ∀ i ≠ j, x i = y i

section Finite

variable [Fintype I] [DecidableEq I]

private def mix (use : Finset I) (x y : ∀ i, A i) : ∀ i, A i :=
  fun i => if i ∈ use then y i else x i

private theorem mix_step (j : I) (use : Finset I) (x y : ∀ i, A i) :
    Fiber j (mix use x y) (mix (insert j use) x y) := by
  intro i ne
  simp [mix, ne]

theorem coordinate_preserved (g : (∀ i, A i) → (∀ i, A i))
    (preserves : ∀ j x y, Fiber j x y → Fiber j (g x) (g y))
    (i : I) (x y : ∀ i, A i) (same : x i = y i) : g x i = g y i := by
  have steps (used : Finset I) (keeps : i ∉ used) : g x i = g (mix used x y) i := by
    induction used using Finset.induction_on with
    | empty =>
      have h : mix ∅ x y = x := funext fun j => by simp [mix]
      rw [h]
    | @insert j used _ ih =>
      have available : i ≠ j := fun eq => keeps (eq ▸ Finset.mem_insert_self j used)
      have smaller : i ∉ used := fun h => keeps (Finset.mem_insert_of_mem h)
      exact (ih smaller).trans (preserves j _ _ (mix_step j used x y) i available)
  have recovered : mix ((Finset.univ : Finset I).erase i) x y = y := by
    funext j
    by_cases hi : j = i
    · subst j
      simp [mix,same]
    · simp [mix,hi]
  have eq := steps ((Finset.univ : Finset I).erase i) (Finset.notMem_erase _ _)
  rwa [recovered] at eq

def component (base : ∀ i, A i) (g : (∀ i, A i) → (∀ i, A i)) (i : I) (a : A i) : A i :=
  g (Function.update base i a) i

theorem component_read (base : ∀ i, A i) (g : (∀ i, A i) → (∀ i, A i))
    (preserves : ∀ j x y, Fiber j x y → Fiber j (g x) (g y))
    (x : ∀ i, A i) (i : I) : component base g i (x i) = g x i :=
  coordinate_preserved g preserves i (Function.update base i (x i)) x (Function.update_self i _ _)

theorem inverse_preserves (g : Equiv.Perm (∀ i, A i))
    (preserves : ∀ j x y, Fiber j (g x) (g y) ↔ Fiber j x y)
    (j : I) (x y : ∀ i, A i) (h : Fiber j x y) : Fiber j (g.symm x) (g.symm y) := by
  apply (preserves j _ _).mp
  simpa only [Equiv.apply_symm_apply] using h

def factorAction (base : ∀ i, A i) (g : Equiv.Perm (∀ i, A i))
    (preserves : ∀ j x y, Fiber j (g x) (g y) ↔ Fiber j x y) (i : I) : Equiv.Perm (A i) where
  toFun := component base g i
  invFun := component base g.symm i
  left_inv a := by
    let x := Function.update base i a
    have h : component base g i a = g x i := rfl
    rw [h, component_read base g.symm (inverse_preserves g preserves),Equiv.symm_apply_apply]
    exact Function.update_self i _ _
  right_inv a := by
    let x := Function.update base i a
    have h : component base g.symm i a = g.symm x i := rfl
    rw [h,component_read base g (fun j x y => (preserves j x y).mpr),Equiv.apply_symm_apply]
    exact Function.update_self i _ _

theorem aut_coordinatewise (base : ∀ i, A i) (g : Equiv.Perm (∀ i, A i))
    (preserves : ∀ j x y, Fiber j (g x) (g y) ↔ Fiber j x y)
    (x : ∀ i, A i) (i : I) : g x i = factorAction base g preserves i (x i) :=
  (component_read base g (fun j x y => (preserves j x y).mpr) x i).symm

end Finite

end RSGPaper.QuarticFactors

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

theorem compares_marker (j : Channel) (a : Pos (d j)) :
    comparison j a marker = (1 : Pos 1) := by
  simp [comparison,Pi.add_apply]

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

theorem classify_of_match (R : Rules d r) (w : Vertex d r) (s : Step d) (fits : Matches R w s) :
    ∃ i, classify R w = some i := by
  have nonempty := (raw_exists R w).mpr ⟨s,fits⟩
  exact ⟨_,dif_pos nonempty⟩

end RSGPaper.QuarticPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticGeometry

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

def Direction (a : Pos d) (x y : Pos d × Lab r) : Prop := x.1 + a = y.1

theorem preserves_position (g : Equiv.Perm (Pos d × Lab r)) (a : Pos d)
    (keeps : ∀ x y, Direction a (g x) (g y) ↔ Direction a x y)
    (x y : Pos d × Lab r) (eq : x.1 = y.1) : (g x).1 = (g y).1 := by
  let z : Pos d × Lab r := (x.1+a,0)
  have first : Direction a (g x) (g z) := (keeps x z).mpr rfl
  have second : Direction a (g y) (g z) := (keeps y z).mpr (by simp only [Direction,z,eq])
  exact add_right_cancel (first.trans second.symm)

def position (g : Equiv.Perm (Pos d × Lab r)) (p : Pos d) : Pos d := (g (p,0)).1

theorem position_read (g : Equiv.Perm (Pos d × Lab r)) (a : Pos d)
    (keeps : ∀ x y, Direction a (g x) (g y) ↔ Direction a x y) (x : Pos d × Lab r) :
    (g x).1 = position g x.1 :=
  preserves_position g a keeps x (x.1,0) rfl

theorem position_commutes (g : Equiv.Perm (Pos d × Lab r)) (a p : Pos d)
    (keeps : ∀ x y, Direction a (g x) (g y) ↔ Direction a x y) :
    position g (p+a) = position g p + a :=
  ((keeps (p,0) (p+a,0)).mpr rfl).symm

theorem position_translation (g : Equiv.Perm (Pos d × Lab r)) (E : Set (Pos d))
    (basis : Submodule.span (ZMod 2) E = ⊤) (nonempty : E.Nonempty)
    (keeps : ∀ a ∈ E, ∀ x y, Direction a (g x) (g y) ↔ Direction a x y) :
    ∀ x, (g x).1 = x.1 + position g 0 := by
  let M : Submodule (ZMod 2) (Pos d) := {
    carrier := {a | ∀ p, position g (p+a) = position g p + a}
    zero_mem' := by intro p; rw [add_zero, add_zero]
    add_mem' := by
      intro a b ha hb p
      change ∀ p, position g (p+a) = position g p+a at ha
      change ∀ p, position g (p+b) = position g p+b at hb
      change position g (p+(a+b)) = position g p+(a+b)
      rw [← add_assoc, hb (p+a), ha p, add_assoc]
    smul_mem' := by
      intro c a ha p
      have binary : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
      change position g (p+c•a) = position g p+c•a
      rcases binary c with rfl | rfl
      · simp
      · simpa only [one_smul] using ha p
  }
  have inM : Submodule.span (ZMod 2) E ≤ M := Submodule.span_le.mpr fun a ha p =>
    position_commutes g a p (keeps a ha)
  rw [basis] at inM
  obtain ⟨a,ha⟩ := nonempty
  intro x
  have all : x.1 ∈ M := inM Submodule.mem_top
  have eq : position g (0+x.1) = position g 0 + x.1 := all 0
  rw [zero_add,add_comm] at eq
  exact (position_read g a (keeps a ha) x).trans eq

theorem label_translation (f : Lab r → Lab r) (E : Set (Module.Dual (ZMod 2) (Lab r)))
    (spans : Submodule.span (ZMod 2) E = ⊤)
    (row : ∀ ℓ ∈ E, ∀ x, ℓ (f x) = ℓ x + ℓ (f 0)) :
    ∀ x, f x = x + f 0 := by
  intro x
  let K : Submodule (ZMod 2) (Module.Dual (ZMod 2) (Lab r)) := {
    carrier := {ℓ | ℓ (f x) = ℓ (x+f 0)}
    zero_mem' := rfl
    add_mem' := by
      intro a b ha hb
      change a (f x) = a (x+f 0) at ha
      change b (f x) = b (x+f 0) at hb
      change a (f x) + b (f x) = a (x+f 0) + b (x+f 0)
      rw [ha,hb]
    smul_mem' := by
      intro c ℓ h
      change ℓ (f x) = ℓ (x+f 0) at h
      change c • ℓ (f x) = c • ℓ (x+f 0)
      rw [h]
  }
  have inK : Submodule.span (ZMod 2) E ≤ K := Submodule.span_le.mpr fun a ha => by
    change a (f x) = a (x+f 0)
    rw [map_add]
    exact row a ha x
  rw [spans] at inK
  funext j
  exact inK (Submodule.mem_top (x := (LinearMap.proj j : Module.Dual (ZMod 2) (Lab r))))

end RSGPaper.QuarticGeometry

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticLane

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

def lane (E : Set (Pos d)) (nozero : 0 ∉ E) : SimpleGraph (Pos d × Lab r) where
  Adj x y := x.1+y.1 ∈ E
  symm := ⟨fun x y h => by simpa only [add_comm] using h⟩
  loopless := ⟨fun x h => by rw [add_self] at h; exact nozero h⟩

theorem span_is_steps (E : Set (Pos d)) {a : Pos d} (inSpan : a ∈ Submodule.span (ZMod 2) E) :
    ∃ w : List (Pos d), (∀ x ∈ w, x ∈ E) ∧ w.sum = a := by
  let S : Submodule (ZMod 2) (Pos d) := {
    carrier := {x | ∃ w : List (Pos d), (∀ a ∈ w, a ∈ E) ∧ w.sum = x}
    zero_mem' := ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl⟩
    add_mem' := by
      rintro x y ⟨u,withinU,valueU⟩ ⟨v,withinV,valueV⟩
      refine ⟨u++v,?_ ,?_⟩
      · intro z inside
        exact (List.mem_append.mp inside).elim (withinU z) (withinV z)
      · rw [List.sum_append,valueU,valueV]
    smul_mem' := by
      intro b x hx
      have two : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
      rcases two b with rfl | rfl
      · refine ⟨[],fun _ h => (List.not_mem_nil h).elim,?_⟩
        simp
      · simpa only [one_smul] using hx
  }
  have includes : Submodule.span (ZMod 2) E ≤ S := by
    apply Submodule.span_le.mpr
    intro x h
    refine ⟨[x],?_ ,?_⟩
    · intro a member
      simpa only [List.mem_singleton.mp member] using h
    · simp
  exact includes inSpan

theorem follows (E : Set (Pos d)) (nozero : 0 ∉ E) (w : List (Pos d))
    (all : ∀ a ∈ w, a ∈ E) (p : Pos d) (x : Lab r) :
    (lane (r := r) E nozero).Reachable (p,x) (p+w.sum,x) := by
  induction w generalizing p with
  | nil => simp
  | cons a steps ih =>
    have adjacency : (lane (r := r) E nozero).Adj (p,x) (p+a,x) := by
      change p+(p+a) ∈ E
      rw [cancel_twice]
      exact all a List.mem_cons_self
    have tail := ih (fun z mem => all z (List.mem_cons_of_mem a mem)) (p+a)
    rw [List.sum_cons,← add_assoc]
    exact adjacency.reachable.trans tail

theorem same_position (E : Set (Pos d)) (nozero : 0 ∉ E)
    {a : Pos d} (member : a ∈ E) (p : Pos d) (x y : Lab r) :
    (lane (r := r) E nozero).Reachable (p,x) (p,y) := by
  let mid : Pos d × Lab r := (p+a,0)
  have first : (lane (r := r) E nozero).Adj (p,x) mid := by
    change p+(p+a) ∈ E
    rwa [cancel_twice]
  have next : (lane (r := r) E nozero).Adj (p,y) mid := by
    change p+(p+a) ∈ E
    rwa [cancel_twice]
  exact first.reachable.trans next.symm.reachable

theorem lane_connected (E : Set (Pos d)) (nozero : 0 ∉ E) (spans : Submodule.span (ZMod 2) E = ⊤)
    (nonempty : E.Nonempty) : (lane (r := r) E nozero).Connected := by
  obtain ⟨a,ha⟩ := nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0,0),?_⟩
  rintro ⟨q,y⟩
  have inSpan : q ∈ Submodule.span (ZMod 2) E := by rw [spans]; exact Submodule.mem_top
  obtain ⟨w,all,sums⟩ := span_is_steps E inSpan
  have first := follows E nozero w all (0 : Pos d) (0 : Lab r)
  rw [sums,zero_add] at first
  exact first.trans (same_position E nozero ha q 0 y)

end RSGPaper.QuarticLane

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticFiberGraph

open QuarticFactors

variable {I : Type} {A : I → Type}

def cylinder (i : I) (S : SimpleGraph (A i)) : SimpleGraph ((j : I) → A j) where
  Adj x y := Fiber i x y ∧ S.Adj (x i) (y i)
  symm := ⟨fun _ _ yes => ⟨fun j ne => (yes.1 j ne).symm,S.adj_symm yes.2⟩⟩
  loopless := ⟨fun x yes => (S.ne_of_adj yes.2) (rfl : x i = x i)⟩

theorem reachable_implies_fiber (i : I) (S : SimpleGraph (A i)) {x y : (j : I) → A j}
    (path : (cylinder i S).Reachable x y) :
    Fiber i x y := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => exact fun _ _ => rfl
  | cons edge tail ih => exact fun j ne => (edge.1 j ne).trans (ih j ne)

variable [DecidableEq I]

def place (i : I) (S : SimpleGraph (A i)) (x : (j : I) → A j) : S →g cylinder i S where
  toFun z := Function.update x i z
  map_rel' := by
    intro u v edge
    refine ⟨fun j ne => ?_,?_⟩
    · rw [Function.update_of_ne ne,Function.update_of_ne ne]
    · change S.Adj (Function.update x i u i) (Function.update x i v i)
      simpa only [Function.update_self] using edge

theorem fiber_implies_reachable (i : I) (S : SimpleGraph (A i)) (connected : S.Connected)
    {x y : (j : I) → A j} (fiber : Fiber i x y) :
    (cylinder i S).Reachable x y := by
  have lifted := (connected.preconnected (x i) (y i)).map (place i S x)
  have xEq : Function.update x i (x i) = x := by
    funext j
    by_cases eq : j=i
    · subst j
      simp
    · simp [Function.update_of_ne eq]
  have yEq : Function.update x i (y i) = y := by
    funext j
    by_cases eq : j=i
    · subst j
      simp
    · rw [Function.update_of_ne eq, fiber j eq]
  change (cylinder i S).Reachable (Function.update x i (x i)) (Function.update x i (y i)) at lifted
  rwa [xEq,yEq] at lifted

theorem reachable_iff (i : I) (S : SimpleGraph (A i)) (connected : S.Connected)
    (x y : (j : I) → A j) : (cylinder i S).Reachable x y ↔ Fiber i x y :=
  ⟨reachable_implies_fiber i S,fiber_implies_reachable i S connected⟩

theorem fiber_of_automorphism (i : I) (S : SimpleGraph (A i)) (connected : S.Connected)
    (g : Equiv.Perm ((j : I) → A j))
    (keeps : ∀ x y, (cylinder i S).Adj (g x) (g y) ↔ (cylinder i S).Adj x y)
    (x y : (j : I) → A j) :
    Fiber i (g x) (g y) ↔ Fiber i x y := by
  rw [← reachable_iff i S connected,← reachable_iff i S connected]
  let forward : cylinder i S →g cylinder i S := ⟨g,fun h => (keeps _ _).mpr h⟩
  let backward : cylinder i S →g cylinder i S := ⟨g.symm,fun {_ _} h => by
    apply (keeps _ _).mp
    simpa only [Equiv.apply_symm_apply] using h⟩
  exact ⟨fun path => by
    have back := path.map backward
    change (cylinder i S).Reachable (g.symm (g x)) (g.symm (g y)) at back
    rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at back,
    fun path => path.map forward⟩

/-- Connected coordinate cylinders connect the full finite product. -/
theorem connected_of_cylinders [Fintype I] (G : SimpleGraph ((j : I) → A j))
    (S : (i : I) → SimpleGraph (A i)) (connected : ∀ i, (S i).Connected)
    (includes : ∀ i, cylinder i (S i) ≤ G) (base : (i : I) → A i) : G.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨base,fun y => ?_⟩
  let mixed (used : Finset I) (i : I) : A i := if i ∈ used then y i else base i
  have steps (used : Finset I) : G.Reachable base (mixed used) := by
    induction used using Finset.induction_on with
    | empty =>
      have start : mixed ∅ = base := funext fun i => by simp [mixed]
      rw [start]
    | @insert i used _ prior =>
      have fiber : Fiber i (mixed used) (mixed (insert i used)) := by
        intro j ne
        simp [mixed,ne]
      have step := fiber_implies_reachable i (S i) (connected i) fiber
      exact prior.trans (step.map (SimpleGraph.Hom.ofLE (includes i)))
  have full : mixed Finset.univ = y := funext fun i => by simp [mixed]
  exact full ▸ steps Finset.univ

end RSGPaper.QuarticFiberGraph

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticPaletteGeometry

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticFactors
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalAction
open QuarticStepUniqueness

variable {d r : Channel → ℕ}

def directions (R : Rules d r) (i : Factor) : Set (Pos (width d i)) :=
  match i with
  | .inl (j,_) => R.geometry j
  | .inr _ => {1}

theorem directions_nonzero (R : Rules d r) (i : Factor) : 0 ∉ directions R i := by
  rcases i with ⟨j,copy⟩ | extra
  · intro zero
    have high := R.geometry_high j 0 zero
    rw [map_zero] at high
    exact zero_ne_one high
  · exact show (0 : Pos 1) ∉ ({1} : Set (Pos 1)) from fun h =>
      zero_ne_one (congrFun (Set.mem_singleton_iff.mp h) 0)

theorem binary_span : Submodule.span Bit ({1} : Set (Pos 1)) = ⊤ := by
  apply top_unique
  intro x _
  have eq : x = x 0 • (1 : Pos 1) := by
    funext i
    have index : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))

def factorGraph (R : Rules d r) (i : Factor) : SimpleGraph (Pos (width d i) × Lab (width r i)) :=
  QuarticLane.lane (directions R i) (directions_nonzero R i)

theorem factor_connected (R : Rules d r)
    (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
    (nonempty : ∀ j, (R.geometry j).Nonempty) (i : Factor) : (factorGraph R i).Connected := by
  apply QuarticLane.lane_connected
  · rcases i with ⟨j,copy⟩ | extra
    · exact spans j
    · exact binary_span
  · rcases i with ⟨j,copy⟩ | extra
    · exact nonempty j
    · exact ⟨1,Set.mem_singleton 1⟩

theorem match_geometry (R : Rules d r) (s : Step d) (i : Factor) (x y : Coordinates d r)
    (fiber : Fiber i x y) (valid : Valid R s)
    (at_i : position R s i = (x i).1 + (y i).1)
    (away : ∀ j ≠ i, position R s j = 0)
    (moves : position R s i ≠ 0) : Matches R (assemble x + assemble y) s := by
  refine ⟨valid,?_ ,?_⟩
  · funext j
    change position R s j = (x j).1+(y j).1
    by_cases eq : j = i
    · subst j
      exact at_i
    · rw [away j eq,fiber j eq,QuarticCayley.double]
  · intro j zero
    have ne : j ≠ i := fun eq => moves (eq ▸ zero)
    change (x j).2+(y j).2 = 0
    rw [fiber j ne,QuarticCayley.double]

def coordinateGraph (R : Rules d r) : SimpleGraph (Coordinates d r) :=
  (baseGraph (palette R)).comap assemble

theorem factor_has_step (R : Rules d r) (i : Factor) {x y : Coordinates d r}
    (adjacent : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y) :
    ∃ s, Matches R (assemble x + assemble y) s ∧ position R s i ∈ directions R i ∧
      ∀ j ≠ i, position R s j = 0 := by
  have support : Fiber i x y := adjacent.1
  have allowed : (x i).1 + (y i).1 ∈ directions R i := adjacent.2
  rcases i with ⟨j,copy⟩ | extra
  · let a := (x (primary j copy)).1 + (y (primary j copy)).1
    let s : Step d := .primary j copy a
    have at_i : position R s (primary j copy) = a := primary_at j copy a
    have away (k : Factor) (ne : k ≠ primary j copy) : position R s k = 0 :=
      primary_away j copy a k ne
    have moves : position R s (primary j copy) ≠ 0 := by
      change primaryGeometry j copy a (primary j copy) ≠ 0
      rw [primary_at]
      exact high_nonzero (R.high j) (R.geometry_high j a allowed)
    exact ⟨s,match_geometry R s (primary j copy) x y support allowed at_i away moves,
      at_i.symm ▸ allowed,away⟩
  · let s : Step d := .binary extra
    have eq : (x (.inr extra)).1 + (y (.inr extra)).1 = 1 := Set.mem_singleton_iff.mp allowed
    have at_i : position R s (.inr extra) = (x (.inr extra)).1 + (y (.inr extra)).1 :=
      (binary_at extra).trans eq.symm
    have away (k : Factor) (ne : k ≠ .inr extra) : position R s k = 0 := binary_away extra k ne
    have moves : position R s (.inr extra) ≠ 0 := by
      change binaryGeometry (d := d) extra (.inr extra) ≠ 0
      rw [binary_at]
      intro zero
      exact one_ne_zero (congrFun zero 0)
    exact ⟨s,match_geometry R s (.inr extra) x y support trivial at_i away moves,
      at_i.symm ▸ allowed,away⟩

theorem step_in_factor (R : Rules d r) (i : Factor) (s : Step d) {x y : Coordinates d r}
    (fits : Matches R (assemble x + assemble y) s) (direction : position R s i ∈ directions R i)
    (away : ∀ j ≠ i, position R s j = 0) :
    (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y := by
  have position_read (j : Factor) : position R s j = (x j).1 + (y j).1 := congrFun fits.2.1 j
  refine ⟨fun j ne => ?_,?_⟩
  · have zero := away j ne
    have p := (position_read j).symm.trans zero
    have z : (x j).2 + (y j).2 = 0 := fits.2.2 j zero
    exact Prod.ext (add_right_cancel (p.trans (QuarticCayley.double (y j).1).symm))
      (add_right_cancel (z.trans (QuarticCayley.double (y j).2).symm))
  · change (x i).1 + (y i).1 ∈ directions R i
    rwa [← position_read i]

theorem includes_factor (R : Rules d r) (i : Factor) :
    QuarticFiberGraph.cylinder i (factorGraph R i) ≤ coordinateGraph R := by
  intro x y adjacent
  obtain ⟨s,fits,_,_⟩ := factor_has_step R i adjacent
  exact classify_of_match R _ s fits

def coordinateAction (g : Equiv.Perm (QuarticGraphSteps.Vertex d r)) : Equiv.Perm (Coordinates d r) :=
  assemble.trans (g.trans assemble.symm)

theorem raw_preserved (R : Rules d r) (g : Equiv.Perm (QuarticGraphSteps.Vertex d r))
    (preserves : g ∈ colored (palette R)) (x y : Coordinates d r) :
    rawColor R (assemble (coordinateAction g x) + assemble (coordinateAction g y)) =
      rawColor R (assemble x + assemble y) := by
  apply (classify_color R _ _).mp
  have h := preserves (assemble x) (assemble y)
  change classify R (g (assemble x) + g (assemble y)) = classify R (assemble x + assemble y) at h
  simpa only [coordinateAction,Equiv.trans_apply,Equiv.apply_symm_apply] using h

theorem preserves_factor (R : Rules d r) (g : Equiv.Perm (QuarticGraphSteps.Vertex d r))
    (preserves : g ∈ colored (palette R)) (i : Factor) (x y : Coordinates d r) :
    let S := QuarticFiberGraph.cylinder i (factorGraph R i)
    S.Adj (coordinateAction g x) (coordinateAction g y) ↔ S.Adj x y := by
  have colors_equal := raw_preserved R g preserves x y
  constructor <;> intro edge
  · obtain ⟨s,fits,dir,away⟩ := factor_has_step R i edge
    exact step_in_factor R i s (same_step R _ _ s fits colors_equal) dir away
  · obtain ⟨s,fits,dir,away⟩ := factor_has_step R i edge
    exact step_in_factor R i s (same_step R _ _ s fits colors_equal.symm) dir away

theorem connected (R : Rules d r) (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
    (nonempty : ∀ j, (R.geometry j).Nonempty) : (baseGraph (palette R)).Connected := by
  apply (SimpleGraph.Iso.comap assemble (baseGraph (palette R))).connected_iff.mp
  exact QuarticFiberGraph.connected_of_cylinders (coordinateGraph R) (factorGraph R)
    (factor_connected R spans nonempty) (includes_factor R) (fun _ => (0,0))

end RSGPaper.QuarticPaletteGeometry

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticPositionAction

open RSGPaper
open RSGRecognition
open QuarticFactors
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem named_factor (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (i : Factor) (x y : Coordinates d r)
    (edge : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y) :
    (coordinateAction g x i).1 + (coordinateAction g y i).1 = (x i).1 + (y i).1 := by
  obtain ⟨s,here,_,_⟩ := factor_has_step R i edge
  have raw := (raw_preserved R g keeps x y).symm
  have image := same_step R _ _ s here raw
  exact (congrFun image.2.1 i).symm.trans (congrFun here.2.1 i)

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

include R keeps spans nonempty in
theorem keeps_fibers (i : Factor) (x y : Coordinates d r) :
    Fiber i (coordinateAction g x) (coordinateAction g y) ↔ Fiber i x y :=
  QuarticFiberGraph.fiber_of_automorphism i (factorGraph R i)
    (factor_connected R spans nonempty i) (coordinateAction g) (preserves_factor R g keeps i) x y

def factorPerm (i : Factor) : Equiv.Perm (Pos (width d i) × Lab (width r i)) :=
  factorAction (fun _ => (0,0)) (coordinateAction g) (keeps_fibers R g keeps spans nonempty) i

theorem factor_read (x : Coordinates d r) (i : Factor) :
    coordinateAction g x i = factorPerm R g keeps spans nonempty i (x i) :=
  aut_coordinatewise _ _ (keeps_fibers R g keeps spans nonempty) x i

theorem named_direction (i : Factor) (a : Pos (width d i)) (allowed : a ∈ directions R i)
    (u v : Pos (width d i) × Lab (width r i)) :
    QuarticGeometry.Direction a (factorPerm R g keeps spans nonempty i u)
      (factorPerm R g keeps spans nonempty i v) ↔ QuarticGeometry.Direction a u v := by
  let base : Coordinates d r := fun _ => (0,0)
  let x := Function.update base i u
  let y := Function.update base i v
  have x_i : x i = u := Function.update_self i u base
  have y_i : y i = v := Function.update_self i v base
  have fibers : Fiber i x y := by
    intro j ne
    simp [x,y,Function.update_of_ne ne]
  have forward_fibers := (keeps_fibers R g keeps spans nonempty i x y).mpr fibers
  have gx_i : coordinateAction g x i = factorPerm R g keeps spans nonempty i u :=
    (factor_read R g keeps spans nonempty x i).trans (congrArg _ x_i)
  have gy_i : coordinateAction g y i = factorPerm R g keeps spans nonempty i v :=
    (factor_read R g keeps spans nonempty y i).trans (congrArg _ y_i)
  have direction_sum (z w : Pos (width d i) × Lab (width r i)) :
      QuarticGeometry.Direction a z w ↔ z.1 + w.1 = a := by
    change z.1+a=w.1 ↔ z.1+w.1=a
    constructor <;> intro e <;> rw [← e,QuarticCayley.cancel_twice]
  simp only [direction_sum]
  constructor
  · intro shift
    have edge : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj
        (coordinateAction g x) (coordinateAction g y) := ⟨forward_fibers,by
      change (coordinateAction g x i).1+(coordinateAction g y i).1 ∈ directions R i
      rw [gx_i,gy_i,shift]
      exact allowed⟩
    have original := (preserves_factor R g keeps i x y).mp edge
    have read := named_factor R g keeps i x y original
    rw [x_i,y_i,gx_i,gy_i,shift] at read
    exact read.symm
  · intro shift
    have edge : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y := ⟨fibers,by
      change (x i).1+(y i).1 ∈ directions R i
      rw [x_i,y_i,shift]
      exact allowed⟩
    have read := named_factor R g keeps i x y edge
    rwa [x_i,y_i,gx_i,gy_i,shift] at read

theorem factor_positions (i : Factor) :
    ∃ shift : Pos (width d i), ∀ x, (factorPerm R g keeps spans nonempty i x).1 = x.1 + shift := by
  have spanning : Submodule.span Bit (directions R i) = ⊤ := by
    rcases i with ⟨j,copy⟩ | extra
    · exact spans j
    · exact binary_span
  have used : (directions R i).Nonempty := by
    rcases i with ⟨j,copy⟩ | extra
    · exact nonempty j
    · exact ⟨1,Set.mem_singleton 1⟩
  exact ⟨_,QuarticGeometry.position_translation (factorPerm R g keeps spans nonempty i)
    (directions R i) spanning used (named_direction R g keeps spans nonempty i)⟩

end RSGPaper.QuarticPositionAction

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
open QuarticPositionAction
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

private theorem comparison_at (j : Channel) (copy : Bool) (a : Pos (d j)) :
    comparison j a (primary j copy) = a := by
  cases copy <;> simp [comparison,Pi.add_apply,primary_away]

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

theorem vertex_read (x : Vertex d r) (i : Factor) :
    ((g x).1 i,(g x).2 i) = factorPerm R g keeps spans nonempty i (x.1 i,x.2 i) := by
  have h := factor_read R g keeps spans nonempty (assemble.symm x) i
  change assemble.symm (g x) i = factorPerm R g keeps spans nonempty i (assemble.symm x i)
  simpa only [coordinateAction,Equiv.trans_apply,Equiv.apply_symm_apply] using h

theorem comparison_projects (j : Channel) (copy : Bool) (a : Pos (d j)) (nonzero : a ≠ 0)
    (ℓ : Lab (r j) →ₗ[Bit] Bit) (selected : ℓ ∈ R.comparisonRows j a) (p : Pos (d j))
    (u : Lab (r j)) :
    ℓ (factorPerm R g keeps spans nonempty (primary j copy) (p,u)).2 =
      ℓ u + ℓ (factorPerm R g keeps spans nonempty (primary j copy) (p,0)).2 := by
  let i := primary j copy
  let s : Step d := .comparison j a
  let x (v : Lab (r j)) : Vertex d r := (Pi.single i p,Pi.single i v)
  let y : Vertex d r := (Pi.single i p + comparison j a,0)
  have fits (v : Lab (r j)) : Matches R (x v+y) s := by
    refine ⟨nonzero,?_ ,?_⟩
    · change comparison j a = (Pi.single i p : Positions d)+(Pi.single i p+comparison j a)
      rw [QuarticCayley.cancel_twice]
    · intro k zero
      have in_other : k ≠ i := by
        intro eq
        subst k
        change comparison j a (primary j copy) = 0 at zero
        rw [comparison_at] at zero
        exact nonzero zero
      change (Pi.single i v : Labels r) k + 0 = 0
      rw [add_zero, Pi.single_eq_of_ne in_other]
  have input_label (v : Lab (r j)) :
      (x v+y).2 (primary j false) + (x v+y).2 (primary j true) = v := by
    cases copy <;> simp [x,y,i,Pi.single_eq_of_ne]
  have preserves_rows (v : Lab (r j)) :
      ℓ ((g (x v)).2 (primary j false) + (g y).2 (primary j false) +
        ((g (x v)).2 (primary j true) + (g y).2 (primary j true))) = ℓ v := by
    have raw_equal := ((classify_color R _ _).mp (by
      show classify R (g (x v)+g y) = classify R (x v+y)
      exact keeps (x v) y)).symm
    have same := same_rows R (x v+y) (g (x v)+g y) s (fits v) raw_equal
    change (R.comparisonRows j a).map (fun row => row ((x v+y).2 (primary j false) +
      (x v+y).2 (primary j true))) = (R.comparisonRows j a).map (fun row =>
        row ((g (x v)).2 (primary j false) + (g y).2 (primary j false) +
        ((g (x v)).2 (primary j true) + (g y).2 (primary j true)))) at same
    rw [input_label v] at same
    exact (map_member same ℓ selected).symm
  have chosen (v : Lab (r j)) : (g (x v)).2 i = (factorPerm R g keeps spans nonempty i (p,v)).2 := by
    have h := congrArg Prod.snd (vertex_read R g keeps spans nonempty (x v) i)
    simpa [x,i] using h
  have other (v : Lab (r j)) : (g (x v)).2 (primary j (!copy)) = (g (x 0)).2 (primary j (!copy)) := by
    have ne : primary j (!copy) ≠ i := by cases copy <;> simp [i]
    have h (w : Lab (r j)) := congrArg Prod.snd (vertex_read R g keeps spans nonempty (x w) (primary j (!copy)))
    have at_zero (w : Lab (r j)) := h w
    simp [x,Pi.single_eq_of_ne ne] at at_zero
    exact (at_zero v).trans (at_zero 0).symm
  let rest : Bit := ℓ ((g y).2 (primary j false)) + ℓ ((g y).2 (primary j true)) +
    ℓ ((g (x 0)).2 (primary j (!copy)))
  have equation (v : Lab (r j)) :
      ℓ (factorPerm R g keeps spans nonempty i (p,v)).2 + rest = ℓ v := by
    have rearranged := preserves_rows v
    simp only [map_add] at rearranged
    rw [← rearranged]
    dsimp only [rest]
    rw [← chosen v,← other v]
    cases copy <;> dsimp [i] <;> abel
  have at_origin := equation 0
  rw [map_zero] at at_origin
  have same_rest : rest = ℓ (factorPerm R g keeps spans nonempty i (p,0)).2 :=
    add_left_cancel (at_origin.trans (QuarticCayley.double _).symm)
  rw [← same_rest,← equation u,add_assoc,QuarticCayley.double,add_zero]

theorem primary_labels (j : Channel) (copy : Bool) (p : Pos (d j))
    (rows_span : Submodule.span Bit (comparisonForms R j) = ⊤) :
    let f := fun u : Lab (r j) => (factorPerm R g keeps spans nonempty (primary j copy) (p,u)).2
    ∀ u, f u = u + f 0 := by
  apply QuarticGeometry.label_translation _ (comparisonForms R j) rows_span
  rintro ℓ ⟨a,nz,member⟩ u
  exact comparison_projects R g keeps spans nonempty j copy a nz ℓ member p u

end RSGPaper.QuarticLabelAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.QuarticColoredChart

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticPositionAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

private theorem bit_translation (f : Bit → Bit) (inj : Function.Injective f) (b : Bit) :
    f b = b + f 0 := by
  have binary : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases binary b with rfl | rfl
  · simp
  · have different : f 1 ≠ f 0 := fun eq => one_ne_zero (inj eq)
    rcases binary (f 0) with at_zero | at_zero <;> rcases binary (f 1) with at_one | at_one
    · exact (different (at_one.trans at_zero.symm)).elim
    · simp [at_zero,at_one]
    · rw [at_zero,at_one]
      decide
    · exact (different (at_one.trans at_zero.symm)).elim

private theorem binary_labels (f : Lab 1 → Lab 1) (inj : Function.Injective f) (u : Lab 1) :
    f u = u + f 0 := by
  let observe (b : Bit) := f (fun _ => b) 0
  have eval_injective : Function.Injective (fun x : Lab 1 => x 0) := by
    intro x y eq
    funext i
    have same : i = 0 := Subsingleton.elim _ _
    simpa only [same] using eq
  have obs_injective : Function.Injective observe := by
    intro x y eq
    have functions := inj (eval_injective eq)
    exact congrFun functions 0
  apply eval_injective
  have constant : (fun _ => u 0) = u := eval_injective rfl
  have zero : (fun _ : Fin 1 => (0 : Bit)) = (0 : Lab 1) := rfl
  have offset := bit_translation observe obs_injective (u 0)
  change f (fun _ => u 0) 0 = u 0 + f (fun _ => 0) 0 at offset
  rwa [constant,zero] at offset

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

theorem extra_label_translation (extra : Bool) (p : Pos 1) :
    let label := fun u : Lab 1 => (factorPerm R g keeps spans nonempty (.inr extra) (p,u)).2
    ∀ u, label u = u + label 0 := by
  let i : Factor := .inr extra
  let component := factorPerm R g keeps spans nonempty i
  obtain ⟨shift,translated⟩ := factor_positions R g keeps spans nonempty i
  apply binary_labels
  intro u v same
  have equal : component (p,u) = component (p,v) := by
    apply Prod.ext
    · exact (translated (p,u)).trans (translated (p,v)).symm
    · exact same
  exact congrArg Prod.snd (component.injective equal)

include keeps spans nonempty in
theorem action_shape (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤) :
    ∃ (shift : Positions d) (profile : (i : Factor) → Pos (width d i) → Lab (width r i)),
      ∀ x i, coordinateAction g x i = ((x i).1 + shift i, (x i).2 + profile i (x i).1) := by
  let profile (i : Factor) (p : Pos (width d i)) := (factorPerm R g keeps spans nonempty i (p,0)).2
  choose shift positions using fun i => factor_positions R g keeps spans nonempty i
  refine ⟨shift,profile,fun x i => ?_⟩
  rw [factor_read R g keeps spans nonempty x i]
  apply Prod.ext
  · exact positions i (x i)
  · rcases i with ⟨j,copy⟩ | extra
    · exact primary_labels R g keeps spans nonempty j copy (x (primary j copy)).1 (rows_span j) _
    · exact extra_label_translation R g keeps spans nonempty extra (x (.inr extra)).1 _

end RSGPaper.QuarticColoredChart

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticPrimaryLayout

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticLabelAction
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection
open QuarticFirstGuardRows

variable {d r data m : ℕ}

theorem geometry_spans (L : Layout d r data m) (enough : 2 ≤ m) :
    Submodule.span Bit (geometrySteps L) = ⊤ := by
  let S := Submodule.span Bit (geometrySteps L)
  have span_image : S.map L.position.toLinearMap = ⊤ := by
    rw [Submodule.map_span]
    change Submodule.span Bit (L.position '' (L.position ⁻¹' geometry)) = ⊤
    rw [Set.image_preimage_eq _ L.position.surjective]
    exact geometry_span enough
  apply top_unique
  intro p _
  have h : L.position p ∈ S.map L.position.toLinearMap := span_image.symm ▸ Submodule.mem_top
  obtain ⟨q,belongs,equal⟩ := h
  exact L.position.injective equal ▸ belongs

theorem geometry_nonempty (L : Layout d r data m) (enough : 2 ≤ m) : (geometrySteps L).Nonempty := by
  let i : Fin m := ⟨0,by omega⟩
  refine ⟨L.position.symm (e i,e i,1),?_⟩
  change L.position (L.position.symm (e i,e i,1)) ∈ geometry
  rw [LinearEquiv.apply_symm_apply]
  change (1 : Bit) = 1 ∧ dot (e i) (e i) = 1
  rw [dot_single]
  simp [BooleanMonomials.indicator]

private abbrev PosIndex (m : ℕ) := Fin m ⊕ Fin m ⊕ Unit

private def axis : PosIndex m → Position m
  | .inl i => uAxis i
  | .inr (.inl i) => vAxis i
  | .inr (.inr _) => wAxis m

private def posBasis (m : ℕ) : Module.Basis (PosIndex m) Bit (Position m) :=
  (Pi.basisFun Bit (Fin m)).prod ((Pi.basisFun Bit (Fin m)).prod (Module.Basis.singleton Unit Bit))

theorem unit_span (m : ℕ) : Submodule.span Bit (unitDirections m) = ⊤ := by
  have single (i : Fin m) : (Pi.single i (1 : Bit) : BooleanMonomials.Cube m) = e i := by
    funext j
    simp [Pi.single_apply,BooleanMonomials.indicator]
  have empty : (0 : BooleanMonomials.Cube m × Bit) = (0,0) := rfl
  have all : Set.range (posBasis m) ⊆ unitDirections m := by
    rintro _ ⟨i,rfl⟩
    have reads : posBasis m i = axis i := by
      rcases i with i | (i | i)
      · simp [posBasis,axis,uAxis,Pi.basisFun_apply,single,empty]
      · simp [posBasis,axis,vAxis,Pi.basisFun_apply,single]
      · cases i
        simp [posBasis,axis,wAxis]
    rw [reads]
    rcases i with i | (i | i)
    · exact Or.inl (Or.inl ⟨i,rfl⟩)
    · exact Or.inl (Or.inr ⟨i,rfl⟩)
    · exact Or.inr (Set.mem_singleton _)
  exact top_unique ((posBasis m).span_eq ▸ Submodule.span_mono all)

private theorem axis_nonzero (i : PosIndex m) : axis i ≠ 0 := by
  intro zero
  rcases i with i | (i | i)
  · have h := congrArg (fun x : Position m => x.1 i) zero
    simpa [axis,uAxis,BooleanMonomials.indicator] using h
  · have h := congrArg (fun x : Position m => x.2.1 i) zero
    simpa [axis,vAxis,BooleanMonomials.indicator] using h
  · have h := congrArg (fun x : Position m => x.2.2) zero
    simpa [axis,wAxis] using h

private theorem posBasis_apply (i : PosIndex m) (x : Position m) :
    (posBasis m).repr x i = pairing (axis i) x := by
  rcases i with i | (i | i) <;> simp [posBasis,axis,Module.Basis.singleton_repr]

private def labelBasis (L : Layout d r data m) :
    Module.Basis (Fin data ⊕ PosIndex m ⊕ PosIndex m) Bit (Lab r) :=
  ((Pi.basisFun Bit (Fin data)).prod ((posBasis m).prod (posBasis m))).map L.label.symm

private theorem basis_data (L : Layout d r data m) (i : Fin data) :
    (labelBasis L).dualBasis (.inl i) = dataRow L i := by
  apply DFunLike.ext
  intro x
  rw [Module.Basis.dualBasis_apply]
  simp [labelBasis,dataRow]

private theorem basis_quad (L : Layout d r data m) (i : PosIndex m) (which : Bool) :
    (labelBasis L).dualBasis (.inr (if which then .inr i else .inl i)) = quadraticRow L (axis i) which := by
  apply DFunLike.ext
  intro x
  rw [Module.Basis.dualBasis_apply]
  cases which <;> simp [labelBasis,quadraticRow,q₁,q₂,posBasis_apply,pairingRow]

theorem rows_span (L : Layout d r data m) :
    Submodule.span Bit {ℓ | ∃ a : Pos d, a ≠ 0 ∧ ℓ ∈ comparisonRows L a} = ⊤ := by
  let rows : Set (Lab r →ₗ[Bit] Bit) := {ℓ | ∃ a : Pos d, a ≠ 0 ∧ ℓ ∈ comparisonRows L a}
  have preimage_ne (a : Position m) (nz : a ≠ 0) : L.position.symm a ≠ 0 := by
    intro zero
    exact nz (L.position.symm.injective (zero.trans (map_zero L.position.symm).symm))
  have data_mem (i : Fin data) : dataRow L i ∈ rows := by
    have nz : uAxis (L.dataInput i) ≠ 0 := axis_nonzero (.inl (L.dataInput i))
    refine ⟨L.position.symm (uAxis (L.dataInput i)),preimage_ne _ nz,?_⟩
    apply List.mem_append.mpr
    right
    apply List.mem_filterMap.mpr
    exact ⟨i, List.mem_finRange _, by simp⟩
  have quadr_mem (i : PosIndex m) (which : Bool) : quadraticRow L (axis i) which ∈ rows := by
    refine ⟨L.position.symm (axis i),preimage_ne _ (axis_nonzero i),?_⟩
    cases which <;> simp [comparisonRows]
  have basis_mem : Set.range (labelBasis L).dualBasis ⊆ rows := by
    rintro _ ⟨i,rfl⟩
    rcases i with i | (i | i)
    · simpa only [basis_data] using data_mem i
    · have eq : (labelBasis L).dualBasis (.inr (.inl i)) = quadraticRow L (axis i) false := basis_quad L i false
      exact eq.symm ▸ quadr_mem i false
    · have eq : (labelBasis L).dualBasis (.inr (.inr i)) = quadraticRow L (axis i) true := basis_quad L i true
      exact eq.symm ▸ quadr_mem i true
  exact top_unique ((labelBasis L).dualBasis.span_eq ▸ Submodule.span_mono basis_mem)

section Channels

variable {D R T M : Channel → ℕ}

end Channels

end RSGPaper.QuarticPrimaryLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticChannelLayout

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticPrimaryLayout

theorem real_group {side : ℕ} (group : Group) (coord : Fin side) : dataGroup (realCoord group coord) = group := rfl

theorem real_support {side : ℕ} (slot : Slot side) (negative : Bool) (g : Group) :
    realCoord g (slot g) ∈ literalSupport slot negative :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))

theorem geometric_width (side : ℕ) : 2 ≤ firstWidth side := by
  unfold firstWidth nativeWidth fieldWidth
  omega

end RSGPaper.QuarticChannelLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticSliceLayout

open QuarticChannelLayout
open QuarticComplementPairs

variable {side : ℕ}

theorem realSupport_injective : Function.Injective (@realSupport side) := by
  intro first second same
  funext g
  have present : realCoord g (first g) ∈ realSupport second := by
    rw [← same]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
  obtain ⟨h,_,eq⟩ := Finset.mem_image.mp present
  have group : h = g := congrArg dataGroup eq
  subst h
  have index := (Prod.mk.inj (Sum.inl.inj eq)).2
  apply Fin.ext
  exact (congrArg (fun i : Fin (side+1) => i.val) index).symm

theorem real_and_fixed_disjoint (slot : Slot side) (t : SliceTerm side) : realSupport slot ≠ sliceSupport t := by
  intro equal
  have present : selector (side := side) t.allocation ∈ realSupport slot := by
    rw [equal]
    simp [sliceSupport]
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp present
  cases eq

end RSGPaper.QuarticSliceLayout

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticField

variable {F : Type} [Field F]

theorem cubicPolar_kernel [CharP F 2] {a b : F} (nonzero : a ≠ 0) :
    cubicPolar a b = 0 ↔ b = 0 ∨ b = a := by
  have eq : a + b = 0 ↔ b = a := by
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq, eq_comm]
  simp [cubicPolar, mul_eq_zero, nonzero, eq]

section Trace

variable [Finite F] [Algebra (ZMod 2) F]

local notation "trace" => Algebra.trace (ZMod 2) F

lemma frobenius_square : Function.Bijective (fun a : F => a ^ 2) := by
  have identity := FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) F
  rw [ZMod.card] at identity
  rw [← identity]
  exact (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F).bijective

lemma trace_square (a : F) : trace (a ^ 2) = trace a := by
  have identity := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) F) a
  rw [ZMod.card] at identity
  rw [← identity, Algebra.trace_eq_of_algEquiv]

theorem trace_polar_coefficient (α a b : F) :
    trace (α * cubicPolar a b) = trace (((α * a ^ 2) ^ 2 + α * a) * b ^ 2) := by
  have left : α * cubicPolar a b = (α * a ^ 2) * b + (α * a) * b ^ 2 := by
    unfold cubicPolar
    ring
  have right : ((α * a ^ 2) ^ 2 + α * a) * b ^ 2 =
      ((α * a ^ 2) * b) ^ 2 + (α * a) * b ^ 2 := by ring
  rw [left, right, map_add, map_add, trace_square]

theorem polar_radical [CharP F 2] {α a : F} (ha : α ≠ 0) :
    (∀ b, trace (α * cubicPolar a b) = 0) ↔ a = 0 ∨ α * a ^ 3 = 1 := by
  have coeff_eq : ((α * a ^ 2) ^ 2 + α * a) = (α * a) * (α * a ^ 3 + 1) := by ring
  have one : ∀ y : F, y + 1 = 0 ↔ y = 1 := by
    intro y
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
  have vanish : (α * a ^ 2) ^ 2 + α * a = 0 ↔ a = 0 ∨ α * a ^ 3 = 1 := by
    rw [coeff_eq, mul_eq_zero, mul_eq_zero, one]
    simp [ha]
  constructor
  · intro all
    apply vanish.mp
    apply (traceForm_nondegenerate (ZMod 2) F).1
    intro b
    obtain ⟨x, rfl⟩ := (frobenius_square (F := F)).surjective b
    rw [Algebra.traceForm_apply, ← trace_polar_coefficient]
    exact all x
  · intro h b
    rw [trace_polar_coefficient, vanish.mpr h, zero_mul, map_zero]

open Polynomial in
theorem polar_radical_card [CharP F 2] {α : F} (ha : α ≠ 0) :
    ({a : F | ∀ b, trace (α * cubicPolar a b) = 0} : Set F).ncard ≤ 4 := by
  classical
  let p : F[X] := X ^ 3 - C α⁻¹
  have p_ne : p ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
  have included : {a : F | ∀ b, trace (α * cubicPolar a b) = 0} ⊆
      ((insert 0 p.roots.toFinset : Finset F) : Set F) := by
    intro a mem
    rcases (polar_radical ha).mp mem with zero | nonzero
    · exact Finset.mem_insert.mpr (Or.inl zero)
    · apply Finset.mem_insert.mpr ∘ Or.inr ∘ Multiset.mem_toFinset.mpr ∘ (mem_roots p_ne).mpr
      have eq : a ^ 3 = α⁻¹ := by
        apply mul_left_cancel₀ ha
        rw [nonzero, mul_inv_cancel₀ ha]
      simp [p, IsRoot, eq]
  have bound := Set.ncard_le_ncard included
  rw [Set.ncard_coe_finset] at bound
  have inserts := Finset.card_insert_le 0 p.roots.toFinset
  have roots := (Multiset.toFinset_card_le p.roots).trans (card_roots_X_pow_sub_C (by decide : 0 < 3) α⁻¹)
  omega

end Trace

end RSGPaper.QuarticField

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticIsotropic

open QuarticField

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

private theorem square_add (a b : F) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc
    _ = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

private theorem polar_add (a b c : F) :
    cubicPolar (a + b) c = cubicPolar a c + cubicPolar b c := by
  have formula (x y : F) : cubicPolar x y = x ^ 2 * y + x * y ^ 2 := by unfold cubicPolar; ring
  rw [formula, formula a c, formula b c, square_add]
  ring

private theorem polar_swap (a b : F) : cubicPolar a b = cubicPolar b a := by unfold cubicPolar; ring

private theorem polar_zero (a : F) : cubicPolar a 0 = 0 := by simp [cubicPolar]

private theorem scalar_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

noncomputable def scalarForm (α : F) : LinearMap.BilinForm (ZMod 2) F :=
  { toFun := fun a =>
    { toFun := fun b => Algebra.trace (ZMod 2) F (α * cubicPolar a b)
      map_add' := by
        intro b c
        rw [polar_swap a (b + c), polar_add, mul_add, map_add, polar_swap b a, polar_swap c a]
      map_smul' := by
        intro c b
        rcases scalar_cases c with rfl | rfl
        · simp [polar_zero]
        · simp }
    map_add' := by
      intro a b
      apply DFunLike.ext
      intro c
      change Algebra.trace (ZMod 2) F (α * cubicPolar (a + b) c) =
        Algebra.trace (ZMod 2) F (α * cubicPolar a c) + Algebra.trace (ZMod 2) F (α * cubicPolar b c)
      rw [polar_add, mul_add, map_add]
    map_smul' := by
      intro c a
      apply DFunLike.ext
      intro b
      change Algebra.trace (ZMod 2) F (α * cubicPolar (c • a) b) = c • Algebra.trace (ZMod 2) F (α * cubicPolar a b)
      rcases scalar_cases c with rfl | rfl
      · simp [cubicPolar]
      · simp }

variable [Finite F]

theorem radical_dimension {α : F} (ha : α ≠ 0) :
    Module.finrank (ZMod 2) (scalarForm α).ker ≤ 2 := by
  classical
  let D := (scalarForm α).ker
  have equals (a : F) : a ∈ D ↔ ∀ b, Algebra.trace (ZMod 2) F (α * cubicPolar a b) = 0 := by
    change (scalarForm α) a = 0 ↔ _
    exact ⟨fun h b => DFunLike.congr_fun h b, fun h => DFunLike.ext _ _ h⟩
  have card : Nat.card D ≤ 4 := by
    change (D : Set F).ncard ≤ _
    rw [show (D : Set F) = {a | ∀ b, Algebra.trace (ZMod 2) F (α * cubicPolar a b) = 0} from Set.ext equals]
    exact polar_radical_card ha
  letI : Fintype D := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at card
  by_contra! large
  have enough : 2 ^ 3 ≤ 2 ^ Module.finrank (ZMod 2) D := Nat.pow_le_pow_right (by decide) large
  omega

theorem isotropic_bound {α : F} (ha : α ≠ 0) (R : Submodule (ZMod 2) F)
    (zero : ∀ a ∈ R, ∀ b ∈ R, Algebra.trace (ZMod 2) F (α * cubicPolar a b) = 0) :
    2 * Module.finrank (ZMod 2) R ≤ Module.finrank (ZMod 2) F + 2 := by
  let B := scalarForm α
  have within : R ≤ B.orthogonal R := by
    intro b hb a ha
    exact zero a ha b hb
  have rk := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) R
  have dim := Submodule.finrank_mono within
  have rad := radical_dimension ha
  have intersection : Module.finrank (ZMod 2) (R ⊓ B.ker : Subspace (ZMod 2) F) ≤
      Module.finrank (ZMod 2) B.ker := Submodule.finrank_mono inf_le_right
  change Module.finrank (ZMod 2) B.ker ≤ 2 at rad
  omega

theorem polar_span_eq_top (R : Submodule (ZMod 2) F)
    (dimension : Module.finrank (ZMod 2) F + 2 < 2 * Module.finrank (ZMod 2) R) :
    Submodule.span (ZMod 2) {z | ∃ a ∈ R, ∃ b ∈ R, z = cubicPolar a b} = ⊤ := by
  let S : Submodule (ZMod 2) F := Submodule.span _ {z | ∃ a ∈ R, ∃ b ∈ R, z = cubicPolar a b}
  have all (x : F) : ∀ ℓ ∈ S.dualAnnihilator, ℓ x = 0 := by
    intro ℓ hℓ
    let t := (Algebra.traceForm (ZMod 2) F).toDual (traceForm_nondegenerate (ZMod 2) F)
    obtain ⟨α, rfl⟩ := t.surjective ℓ
    have zero : ∀ a ∈ R, ∀ b ∈ R, Algebra.trace (ZMod 2) F (α * cubicPolar a b) = 0 :=
      fun a ha b hb => (Submodule.mem_dualAnnihilator (W := S) (t α)).mp hℓ (cubicPolar a b)
        (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)
    have αzero : α = 0 := by
      by_contra ha
      exact (not_le_of_gt dimension) (isotropic_bound ha R zero)
    rw [αzero, map_zero]
    rfl
  apply top_unique
  intro x _
  exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S x).mp (all x)

end RSGPaper.QuarticIsotropic

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticFieldCoordinates

open BooleanMonomials
open QuarticChannelLayout
open QuarticField
open QuarticIsotropic

def paddingMap (data : ℕ) : Cube (data+3) →ₗ[Bit] BinaryField (fieldWidth data) :=
  (coordinates (fieldWidth data) (by unfold fieldWidth; omega)).toLinearMap.comp
    ((splitCube data (data+3)).symm.toLinearMap.comp (LinearMap.inr _ _ _))

def padding (data : ℕ) : Submodule Bit (BinaryField (fieldWidth data)) := LinearMap.range (paddingMap data)

theorem padding_rank (data : ℕ) : Module.finrank Bit (padding data) = data+3 := by
  have injective : Function.Injective (paddingMap data) := by
    apply (coordinates (fieldWidth data) (by unfold fieldWidth; omega)).injective.comp
    exact (splitCube data (data+3)).symm.injective.comp (fun _ _ eq => congrArg Prod.snd eq)
  have rank := (LinearEquiv.ofInjective (paddingMap data) injective).finrank_eq
  have cube : Module.finrank Bit (Cube (data+3)) = data+3 := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun Bit (Fin (data+3))),Fintype.card_fin]
  rw [cube] at rank
  exact rank.symm

theorem padding_polars (data : ℕ) :
    Submodule.span Bit {z | ∃ a ∈ padding data, ∃ b ∈ padding data, z = cubicPolar a b} = ⊤ := by
  apply polar_span_eq_top
  rw [padding_rank,GaloisField.finrank 2 (show fieldWidth data ≠ 0 by unfold fieldWidth; omega)]
  unfold fieldWidth
  omega



end RSGPaper.QuarticFieldCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticSliceCoefficients

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticFieldCoordinates

variable {side : ℕ}

theorem real_read (weight : Slot side → Bit) (slot : Slot side) :
    realQuartic weight (realSupport slot) = weight slot := by
  classical
  unfold realQuartic
  rw [Finset.sum_eq_single slot]
  · simp
  · intro other _ distinct
    exact if_neg fun same => distinct (realSupport_injective same)
  · simp

theorem cubic_read (weight : Slot side → Bit) (support : Finset (DataIndex side))
    (three : support.card = 3) : channelCoefficients weight support = fixedCubic side support := by
  have fixed : ∀ term : SliceTerm side, sliceSupport term ≠ support := by
    intro term equal
    rw [← equal,slice_card] at three
    omega
  have real : ∀ slot : Slot side, realSupport slot ≠ support := by
    intro slot equal
    rw [← equal,realSupport_card] at three
    omega
  rw [channelCoefficients,fixed_vanishes fixed,real_vanishes weight real,add_zero,add_zero]

theorem slot_read (weight : Slot side → Bit) (slot : Slot side) :
    channelCoefficients weight (realSupport slot) = weight slot := by
  have diff : realSupport slot ≠ polarityTags side := by
    intro equal
    have sizes := congrArg Finset.card equal
    rw [realSupport_card,polarity_card] at sizes
    omega
  rw [channelCoefficients,fixedCubic,if_neg diff,zero_add,
    fixed_vanishes (fun term => (real_and_fixed_disjoint slot term).symm),zero_add,real_read]

theorem potential_read (weight : Slot side → Bit) (support : Finset (DataIndex side)) :
    potential weight (support.map (index side).toEmbedding) = channelCoefficients weight support := by
  rw [potential,Finset.map_map]
  congr 1
  ext i
  simp



end RSGPaper.QuarticSliceCoefficients

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticPotential

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

theorem coeff_zero_function (A : Finset (Fin k)) : coefficients (0 : Cube k → Bit) A = 0 := by
  have zero : eval (0 : Coefficients k) = (0 : Cube k → Bit) := by
    funext x
    simp [eval]
  rw [← zero,coefficients_eval]
  rfl

end RSGPaper.QuarticPotential

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticTripleGuard

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

theorem direction_square (a : Cube k) (f : Cube k → Bit) : direction a (direction a f) = 0 := by
  funext x
  simp only [direction,add_assoc,QuarticCayley.double,add_zero]
  calc
    _ = (f x+f x)+(f (x+a)+f (x+a)) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero,Pi.zero_apply]

theorem direction_ignore (a b : Cube k) (f : Cube k → Bit) (ignores : direction a f = 0) :
    direction (b+a) f = direction b f := by
  funext x
  have vanish := congrFun ignores (x+b)
  change f ((x+b)+a)+f (x+b) = 0 at vanish
  have eq : f ((x+b)+a) = f (x+b) :=
    add_right_cancel (vanish.trans (QuarticCayley.double (f (x+b))).symm)
  simp only [direction,← add_assoc,eq]

theorem gradient_axis (c : Coefficients k) (i : Fin k) :
    coordinate (gradient c) i = direction (e i) (eval c) := by
  funext x
  exact derivative_eval i c x

/-- The triple scalar guard reads the mixed third squarefree derivative of the potential. -/
theorem triple_row (c : Coefficients k) (i j l : Fin k) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x =
      direction (e i) (direction (e j) (direction (e l) (eval c))) x := by
  let f := eval c
  let a := e i+e j+e l
  have i_read : direction a (direction (e i) f) = direction (e j+e l) (direction (e i) f) := by
    have reorder : a = (e j+e l)+e i := by dsimp [a]; abel
    rw [reorder,direction_ignore (e i) _ _ (direction_square (e i) f)]
  have j_read : direction a (direction (e j) f) = direction (e i+e l) (direction (e j) f) := by
    have reorder : a = (e i+e l)+e j := by dsimp [a]; abel
    rw [reorder,direction_ignore (e j) _ _ (direction_square (e j) f)]
  have l_read : direction a (direction (e l) f) = direction (e i+e j) (direction (e l) f) :=
    direction_ignore _ _ _ (direction_square (e l) f)
  unfold scalar
  rw [QuarticFirstPolar.dot_left_add,QuarticFirstPolar.dot_left_add,dot_single i,dot_single j,dot_single l]
  change direction a (coordinate (gradient c) i) x + direction a (coordinate (gradient c) j) x +
    direction a (coordinate (gradient c) l) x = direction (e i) (direction (e j) (direction (e l) f)) x
  rw [gradient_axis c i,gradient_axis c j,gradient_axis c l]
  change direction a (direction (e i) f) x + direction a (direction (e j) f) x +
    direction a (direction (e l) f) x = _
  rw [i_read,j_read,l_read,direction_join,direction_join,direction_join]
  simp only [direction_commute (e j) (e i),direction_commute (e l) (e i),direction_commute (e l) (e j)]
  let ij := direction (e i) (direction (e j) f) x
  let il := direction (e i) (direction (e l) f) x
  let jl := direction (e j) (direction (e l) f) x
  let triple := direction (e i) (direction (e j) (direction (e l) f)) x
  change (ij+il+triple)+(ij+jl+triple)+(il+jl+triple)=triple
  calc
    _ = triple+(ij+ij)+(il+il)+(jl+jl)+(triple+triple) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

theorem triple_row_eval (c : Coefficients k) (i j l : Fin k) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x = eval (tripleCoefficients c i j l) x := by
  have read (coord : Fin k) (coeff : Coefficients k) :
      eval (derivative coord coeff) = direction (e coord) (eval coeff) :=
    funext (derivative_eval coord coeff)
  rw [triple_row,tripleCoefficients,read i,read j,read l]

theorem triple_coeff_read (c : Coefficients k) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (S : Finset (Fin k)) :
    tripleCoefficients c i j l S =
      if i ∉ S ∧ j ∉ S ∧ l ∉ S then c (insert l (insert j (insert i S))) else 0 := by
  classical
  by_cases im : i ∈ S
  · simp [tripleCoefficients,derivative,im]
  · by_cases jm : j ∈ S
    · simp [tripleCoefficients,derivative,im,jm]
    · by_cases lm : l ∈ S
      · simp [tripleCoefficients,derivative,im,jm,lm,Ne.symm ij]
      · simp [tripleCoefficients,derivative,im,jm,lm,Ne.symm ij,Ne.symm il,Ne.symm jl]

theorem triple_coeff_affine (c : Coefficients k) (bound : ∀ S, 4 < S.card → c S = 0)
    {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (S : Finset (Fin k)) (large : 1 < S.card) :
    tripleCoefficients c i j l S = 0 := by
  rw [triple_coeff_read c ij il jl]
  split
  · rename_i missing
    have j_new : j ∉ insert i S := by simp [Ne.symm ij,missing.2.1]
    have l_new : l ∉ insert j (insert i S) := by simp [Ne.symm il,Ne.symm jl,missing.2.2]
    apply bound
    rw [Finset.card_insert_of_notMem l_new,Finset.card_insert_of_notMem j_new,
      Finset.card_insert_of_notMem missing.1]
    omega
  · rfl

theorem eval_affine_coeffs (c : Coefficients k) (degree : ∀ S, 1 < S.card → c S = 0) (x : Cube k) :
    eval c x = c ∅ + ∑ j : Fin k, c {j} * x j := by
  classical
  let singletons := (Finset.univ : Finset (Fin k)).image (fun j => ({j} : Finset (Fin k)))
  let affine := insert (∅ : Finset (Fin k)) singletons
  have excludes : (∅ : Finset (Fin k)) ∉ singletons := by
    intro member
    obtain ⟨j,_,equal⟩ := Finset.mem_image.mp member
    exact Finset.singleton_ne_empty _ equal
  have ignore (S : Finset (Fin k)) (_ : S ∈ Finset.univ) (outside : S ∉ affine) : c S * monomial S x = 0 := by
    have big : 1 < S.card := by
      by_contra h
      have shapes : S.card = 0 ∨ S.card = 1 := by omega
      rcases shapes with none | one
      · exact outside (Finset.mem_insert.mpr (Or.inl (Finset.card_eq_zero.mp none)))
      · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp one
        exact outside (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [degree S big,zero_mul]
  unfold eval
  rw [← Finset.sum_subset (Finset.subset_univ affine) ignore]
  change (∑ S ∈ insert (∅ : Finset (Fin k)) singletons, c S * monomial S x) = _
  rw [Finset.sum_insert excludes]
  change c ∅ * monomial ∅ x +
    (∑ S ∈ (Finset.univ : Finset (Fin k)).image (fun j => ({j} : Finset (Fin k))), c S * monomial S x) = _
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  simp [monomial]

/-- A triple guard has an explicit affine offset and one linear coefficient per complementary axis. -/
theorem triple_affine_row (c : Coefficients k) (bound : ∀ S, 4 < S.card → c S = 0)
    {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x = c {l,j,i} +
      ∑ q : Fin k, tripleCoefficients c i j l {q} * x q := by
  rw [triple_row_eval,eval_affine_coeffs (tripleCoefficients c i j l) (triple_coeff_affine c bound ij il jl)]
  rw [triple_coeff_read c ij il jl]
  simp

end RSGPaper.QuarticTripleGuard

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticSliceRead

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor

variable {side : ℕ}

theorem canonical_entries (weight : Slot side → Bit) : QuarticEntries (potential weight) weight :=
  fun T _ => potential_read weight T

theorem core_basis (g : Group) (i : Fin (side+1)) :
    core g (coreBasis side i) = named (.inl (g,i)) := by
  simp [core]

end RSGPaper.QuarticSliceRead

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCoreCoordinates

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead

variable {side : ℕ}

def coreRead (g : Group) (i : DataIndex side) : FieldAt side →ₗ[Bit] Bit :=
  match i with
  | .inl (h,j) => if h = g then (coreBasis side).dualBasis j else 0
  | .inr _ => 0

theorem read_named (i j : DataIndex side) : named i (index side j) = if i = j then 1 else 0 := by
  unfold named
  simp [indicator,eq_comm]

theorem read_core (g : Group) (i : DataIndex side) (x : FieldAt side) :
    core g x (index side i) = coreRead g i x := by
  let B := coreBasis side
  have same : (LinearMap.proj (index side i)).comp (core g) = coreRead g i := by
    apply B.ext
    intro q
    change core g (B q) (index side i) = coreRead g i (B q)
    rw [core_basis,read_named]
    rcases i with ⟨h,j⟩ | aux
    · by_cases same : h = g
      · subst h
        simp [coreRead,B,Finsupp.single_apply]
      · simp [coreRead,Ne.symm same,same]
    · simp [coreRead]
  exact DFunLike.congr_fun same x

theorem core_vectors_read (v : Group → FieldAt side) (h : Group) (i : Fin (side+1)) :
    coreVectors v (index side (.inl (h,i))) = (coreBasis side).dualBasis i (v h) := by
  rw [coreVectors,Finset.sum_apply,Finset.sum_eq_single h]
  · simp [read_core,coreRead]
  · intro j _ distinct
    simp [read_core,coreRead,Ne.symm distinct]
  · simp

end RSGPaper.QuarticCoreCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticScalarGuards

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticPotential

variable {k : ℕ}

theorem diagonal_degree (L : Cube k →ₗ[Bit] Cube k) : Kills 3 (fun a => dot a (L a)) := by
  have sum : (fun a => dot a (L a)) = ∑ i : Fin k, fun a : Cube k => a i * L a i := by
    funext a
    rw [dot,Finset.sum_apply]
  rw [sum]
  refine kills_sum 3 (Finset.univ : Finset (Fin k)) _ (fun i _ => ?_)
  let coordinate : Cube k →ₗ[Bit] Bit := LinearMap.proj i
  let read : Cube k →ₗ[Bit] Bit := coordinate.comp L
  change Kills 3 ((coordinate : Cube k → Bit) * (read : Cube k → Bit))
  exact kills_product 1 1 coordinate read (kills_linear coordinate) (kills_linear read)

theorem cubic_killed_in_three (c : Coefficients k) (cubic : Cubic c) (degree : Kills 3 (eval c)) : c = 0 := by
  funext S
  by_cases size : S.card = 3
  · obtain ⟨i,j,l,ij,il,jl,rfl⟩ := Finset.card_eq_three.mp size
    have vanish : partialDirection l (partialDirection j (partialDirection i (eval c))) = 0 :=
      degree (e i) (e j) (e l)
    have value := congrArg (fun g => coefficients g (∅ : Finset (Fin k))) vanish
    rw [coeff_zero_function] at value
    have j_out : j ∉ ({l} : Finset (Fin k)) := by simpa
    have i_out : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
    rw [coeff_partial,if_neg (Finset.notMem_empty l),Finset.insert_empty,coeff_partial,if_neg j_out,
      coeff_partial,if_neg i_out,coefficients_eval] at value
    exact value
  · exact cubic S size

/-- Identical scalar offsets fix the cubic coefficients and the alternating linear freedom. -/
theorem scalar_offsets (c c₀ : Coefficients k) (hc : Cubic c) (hc₀ : Cubic c₀)
    (L L₀ : Cube k →ₗ[Bit] Cube k)
    (same : ∀ a, eval c a + dot a (L a) = eval c₀ a + dot a (L₀ a)) :
    c = c₀ ∧ ∀ a, dot a ((L+L₀) a) = 0 := by
  have cubic : Cubic (c+c₀) := by
    intro S size
    change c S + c₀ S = 0
    rw [hc S size,hc₀ S size,add_zero]
  have sum_zero (a : Cube k) : eval (c+c₀) a + dot a ((L+L₀) a) = 0 := by
    simp only [eval_add,LinearMap.add_apply,QuarticFirstPolar.dot_right_add]
    calc
      _ = (eval c a+dot a (L a))+(eval c₀ a+dot a (L₀ a)) := by abel
      _ = _ := by rw [same a,QuarticCayley.double]
  have diagonal : eval (c+c₀) = fun a => dot a ((L+L₀) a) := by
    funext a
    exact add_right_cancel ((sum_zero a).trans (QuarticCayley.double _).symm)
  have vanish : c+c₀ = 0 := cubic_killed_in_three _ cubic (diagonal.symm ▸ diagonal_degree (L+L₀))
  constructor
  · funext S
    have entries : c S + c₀ S = 0 := congrFun vanish S
    exact add_right_cancel (entries.trans (QuarticCayley.double (c₀ S)).symm)
  · intro a
    have zero := sum_zero a
    rw [vanish] at zero
    simpa [eval] using zero

theorem correction_of_offsets (f base : Cube k → Cube k) (isStable : Stable f) (baseStable : Stable base)
    (origin : f 0 = base 0) (same : ∀ a, scalar a f 0 = scalar a base 0) :
    ∃ L : Cube k →ₗ[Bit] Cube k, (∀ a, dot a (L a) = 0) ∧ ∀ x, f x = base x + L x := by
  obtain ⟨c,A,b,cubic,repr⟩ := exists_cubic_affine f isStable
  obtain ⟨c₀,A₀,b₀,cubic₀,repr₀⟩ := exists_cubic_affine base baseStable
  have offsets (a : Cube k) : eval c a + dot a (A a) = eval c₀ a + dot a (A₀ a) := by
    have equal := same a
    rw [funext repr,funext repr₀,offset_of_cubic_affine c cubic,offset_of_cubic_affine c₀ cubic₀] at equal
    exact equal
  obtain ⟨sameC,alternating⟩ := scalar_offsets c c₀ cubic cubic₀ A A₀ offsets
  have constants : b = b₀ := by
    rw [repr 0,repr₀ 0,sameC] at origin
    simp only [map_zero,add_zero] at origin
    exact add_left_cancel origin
  refine ⟨A+A₀,alternating,fun x => ?_⟩
  rw [repr x,repr₀ x,sameC,constants,LinearMap.add_apply]
  calc
    _ = gradient c₀ x + A x + b₀ + 0 := by rw [add_zero]
    _ = gradient c₀ x + A x + b₀ + (A₀ x + A₀ x) := by rw [QuarticCayley.double]
    _ = _ := by abel

end RSGPaper.QuarticScalarGuards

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

end RSGPaper.QuarticGaugeCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

noncomputable section

namespace RSGPaper.QuarticNativeCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection
open QuarticGaugeCoordinates
open QuarticScalarGuards

variable {m : ℕ}

theorem polar_annihilates (a b : Position m) : pairing a (polar a b) = 0 := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change dot u (s•y+t•v)+dot v (s•x+t•u)+s*(dot u y+dot x v)=0
  simp only [dot_right_add,dot_right_smul,mul_add,dot_swap v x,dot_swap v u]
  calc
    _ = (s*dot u y+s*dot u y)+(s*dot x v+s*dot x v)+(t*dot u v+t*dot u v) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

theorem profile_origin (M : Cube m →ₗ[Bit] Cube m) : profile M 0 = 0 := by
  simp [profile,quadratic,dot]

theorem canonical_stable (M : Cube m →ₗ[Bit] Cube m) (a x : Position m) :
    scalarNative a (profile M) x = scalarNative a (profile M) 0 := by
  simp only [scalarNative,canonical_difference,pairing_add_right,polar_annihilates,add_zero]

theorem native_correction (f base : Position m → Position m)
    (f_stable : ∀ a x, scalarNative a f x = scalarNative a f 0)
    (base_stable : ∀ a x, scalarNative a base x = scalarNative a base 0)
    (origin : f 0 = base 0) (offsets : ∀ a, scalarNative a f 0 = scalarNative a base 0) :
    ∃ L : Position m →ₗ[Bit] Position m, (∀ a, pairing a (L a) = 0) ∧ ∀ x, f x = base x + L x := by
  let E := coordinates m
  have zero : inCoordinates f 0 = inCoordinates base 0 := by
    simp [inCoordinates,origin]
  have at_zero (a : Cube (dimension m)) : scalar a (inCoordinates f) 0 = scalar a (inCoordinates base) 0 := by
    obtain ⟨u,rfl⟩ := E.surjective a
    change scalar (coordinates m u) (inCoordinates f) 0 = scalar (coordinates m u) (inCoordinates base) 0
    rw [← map_zero (coordinates m),scalar_coordinates,scalar_coordinates]
    exact offsets u
  obtain ⟨C,alternating,repr⟩ := correction_of_offsets (inCoordinates f) (inCoordinates base)
    (stable_coordinates f f_stable) (stable_coordinates base base_stable) zero at_zero
  let L := E.symm.toLinearMap.comp (C.comp E.toLinearMap)
  refine ⟨L,fun a => ?_,fun x => ?_⟩
  · rw [← dot_coordinates]
    change dot (E a) (E (E.symm (C (E a)))) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact alternating (E a)
  · apply E.injective
    rw [map_add]
    change E (f x) = E (base x)+E (E.symm (C (E x)))
    rw [LinearEquiv.apply_symm_apply]
    simpa only [E,inCoordinates,LinearEquiv.symm_apply_apply] using repr (E x)

end RSGPaper.QuarticNativeCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondProfile

open QuarticField
open QuarticSecondPolar
open QuarticGaugeCoordinates
open QuarticNativeCorrection
open QuarticFirstPolar

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

private theorem fieldPolar_symm (a b : F) : fieldPolar a b = fieldPolar b a := by
  change cubicPolar a b = cubicPolar b a
  unfold cubicPolar
  ring

private theorem fieldPolar_self (a : F) : fieldPolar a a = 0 := by
  change cubicPolar a a = 0
  simp [cubicPolar,CharTwo.add_self_eq_zero]

/-- The coordinate evaluation of a gradient supported in the first two blocks. -/
def evaluatePair (x : Position F) (y : Gradient F) : K := y.1 x.1 + x.2.1 y.2.1

theorem polar_alternating (a b : Position F) : evaluatePair a (secondPolar a b) = 0 := by
  change (a.2.1.comp (fieldPolar b.1) + b.2.1.comp (fieldPolar a.1)) a.1 +
    a.2.1 (fieldPolar a.1 b.1) = 0
  simp only [LinearMap.add_apply,LinearMap.comp_apply,fieldPolar_self,map_zero,add_zero]
  rw [fieldPolar_symm b.1 a.1,QuarticCayley.double]

theorem origin (linear : F →ₗ[K] F) : secondProfile linear 0 = 0 := by
  apply Prod.ext
  · apply DFunLike.ext
    intro x
    change (0 : Dual F) (fieldPolar 0 x) = 0
    rfl
  · apply Prod.ext
    · change squarefreePart linear 0 + 0 = 0
      simp [squarefreePart]
    · rfl

variable {m : ℕ}

theorem stable (P : QuarticDirectionSpan.Position m →ₗ[K] Position F)
    (embed : Gradient F →ₗ[K] QuarticDirectionSpan.Position m) (linear : F →ₗ[K] F)
    (compatible : ∀ x y, y.2.2 = 0 → pairing x (embed y) = evaluatePair (P x) y)
    (a x : QuarticDirectionSpan.Position m) :
    scalarNative a (native P embed linear) x = scalarNative a (native P embed linear) 0 := by
  have vanish (z : QuarticDirectionSpan.Position m) : pairing a (embed (secondPolar (P a) (P z))) = 0 :=
    (compatible a _ rfl).trans (polar_alternating (P a) (P z))
  unfold scalarNative
  simp only [native_difference,QuarticFirstCorrection.pairing_add_right,vanish,add_zero]

end RSGPaper.QuarticSecondProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNativeSecond

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates

theorem dot_split (n m : ℕ) (x y : Cube (n+m)) :
    CubicGauge.dot x y = CubicGauge.dot ((splitCube n m) x).1 ((splitCube n m) y).1 +
      CubicGauge.dot ((splitCube n m) x).2 ((splitCube n m) y).2 := by
  unfold CubicGauge.dot
  exact Fin.sum_univ_add (fun j => x j*y j)

theorem dot_blocks (data : ℕ) (x y : Cube (nativeWidth data)) :
    CubicGauge.dot x y = CubicGauge.dot (blocks data x).1 (blocks data y).1 +
      (CubicGauge.dot (blocks data x).2.1 (blocks data y).2.1 +
        CubicGauge.dot (blocks data x).2.2 (blocks data y).2.2) := by
  rw [dot_split (width data) (width data+width data),dot_split (width data) (width data)]
  rfl

theorem compatible (data : ℕ) (x : QuarticDirectionSpan.Position (nativeWidth data))
    (y : QuarticSecondPolar.Gradient (E data)) (zero : y.2.2 = 0) :
    QuarticFirstPolar.pairing x (embedding data y) = QuarticSecondProfile.evaluatePair (projection data x) y := by
  let v := (outputFields data).symm y
  have represented : outputFields data v = y := (outputFields data).apply_symm_apply y
  rw [← represented] at zero ⊢
  have last : (blocks data v).2.2 = 0 := by
    apply (coordinates (width data) (width_pos data)).injective
    change coordinates _ (width_pos data) (blocks data v).2.2 = 0 at zero
    simpa only [map_zero] using zero
  unfold QuarticFirstPolar.pairing
  change CubicGauge.dot x.1 ((outputFields data).symm (outputFields data v)) +
      CubicGauge.dot x.2.1 0 + x.2.2*0 = _
  rw [(outputFields data).symm_apply_apply]
  have rightZero : CubicGauge.dot x.2.1 0 = 0 := by simp [CubicGauge.dot]
  rw [rightZero,mul_zero,add_zero,add_zero,dot_blocks,last]
  change _ = dualCoordinates _ (width_pos data) (blocks data v).1
      (coordinates _ (width_pos data) (blocks data x.1).1) +
    dualCoordinates _ (width_pos data) (blocks data x.1).2.1
      (coordinates _ (width_pos data) (blocks data v).2.1)
  rw [dual_evaluate,dual_evaluate,QuarticFirstPolar.dot_swap (blocks data v).2.1]
  simp [CubicGauge.dot]

theorem stable (data : ℕ) (a x : QuarticDirectionSpan.Position (nativeWidth data)) :
    QuarticGaugeCoordinates.scalarNative a (profile data) x =
      QuarticGaugeCoordinates.scalarNative a (profile data) 0 :=
  QuarticSecondProfile.stable _ _ _ (compatible data) a x

end RSGPaper.QuarticNativeSecond

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticMask

open BooleanMonomials
open CubicGauge
open QuarticFirstPolar

variable {k : ℕ}

theorem project_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    project keep x i = if keep i then x i else 0 := by
  cases h : keep i <;> simp [project,h]

theorem symmetric (keep : Fin k → Bool) (u v : Cube k) :
    dot u (project keep v) = dot v (project keep u) := by
  simp only [dot]
  apply Finset.sum_congr rfl
  intro i _
  rw [project_read,project_read]
  cases h : keep i <;> simp [h,mul_comm]

theorem complement_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    (x + project keep x) i = if keep i then 0 else x i := by
  have twice : ∀ b : Bit, b+b=0 := by decide
  cases h : keep i <;> simp [project_read,h,twice]

theorem complement_moves (keep : Fin k → Bool) (x : Cube k) (i : Fin k)
    (outside : keep i = false) (nonzero : x i ≠ 0) : x+project keep x ≠ 0 := by
  intro eq
  have atI := congrFun eq i
  rw [complement_read,outside] at atI
  exact nonzero atI

theorem geometry_with_mask (keep : Fin k → Bool) (a : QuarticDirectionSpan.Position k)
    (geom : a ∈ QuarticDirectionSpan.geometry) : pairing a (profile (project keep) a) = 1 :=
  geometry_offset (project keep) (symmetric keep) a geom

theorem active_clause_moves (keep : Fin k → Bool) (u : Cube k) (i : Fin k)
    (outside : keep i = false) (nonzero : u i ≠ 0) : profile (project keep) (u,0,1) ≠ 0 := by
  intro eq
  have v := congrArg (fun a : QuarticDirectionSpan.Position k => a.2.1) eq
  change (1 : Bit) • u + project keep u = 0 at v
  rw [one_smul] at v
  exact complement_moves keep u i outside nonzero v

end RSGPaper.QuarticMask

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

def b {side : ℕ} (x : Data side) : Position side := (firstInput x + mask side (firstInput x),0,0)

theorem first_offset {side : ℕ} (x : Data side) : firstProfile side (a x) = QuarticFirstPolar.polar (a x) (b x) :=
  QuarticFirstPolar.clause_offset (mask side) (firstInput x)

theorem firstBlock {side : ℕ} (x : Data side) :
    (blocks (dataWidth side) (firstInput x)).1 = (splitCube (dataWidth side) (dataWidth side+3)).symm (x,0) := by
  apply (coordinates (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)).injective
  exact congrArg Prod.fst (firstFields x)

theorem blocks_first_read (data : ℕ) (u : Cube (nativeWidth data)) (i : Fin (fieldWidth data)) :
    (blocks data u).1 i = u (i.castAdd (fieldWidth data+fieldWidth data)) := rfl

theorem data_read {side : ℕ} (x : Data side) (i : Fin (dataWidth side)) :
    firstInput x ((layout side).dataInput i) = x i := by
  have same : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [same]
  calc
    _ = (blocks (dataWidth side) (firstInput x)).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read (dataWidth side) (firstInput x) (i.castAdd (dataWidth side+3))).symm
    _ = _ := by rw [firstBlock]; simp [splitCube]

theorem complement_firstBlock {side : ℕ} (x : Data side) :
    (blocks (dataWidth side) (b x).1).1 =
      (splitCube (dataWidth side) (dataWidth side+3)).symm (QuarticClauseBit.excludeGroup (group side) 0 x,0) := by
  funext i
  rw [blocks_first_read]
  change (firstInput x + QuarticMask.project (keepFirst side) (firstInput x))
    (i.castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))) = _
  rw [QuarticMask.complement_read,← blocks_first_read _ (firstInput x),firstBlock]
  refine Fin.addCases ?_ ?_ i
  · intro j
    have inside : ((j.castAdd (dataWidth side+3)).castAdd
      (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))).val < dataWidth side := j.isLt
    by_cases selected : group side j = 0
    · simp [keepFirst,inside,selected,QuarticClauseBit.excludeGroup,splitCube]
    · simp [keepFirst,inside,selected,QuarticClauseBit.excludeGroup,splitCube]
  · intro j
    have outside : ¬ ((j.natAdd (dataWidth side)).castAdd
      (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))).val < dataWidth side := by
      change ¬ dataWidth side + j.val < dataWidth side
      omega
    rw [keepFirst,dif_neg outside]
    simp [splitCube]

theorem active_moves {side : ℕ} (slot : Slot side) (negative : Bool) :
    firstProfile side (a (literal slot negative)) ≠ 0 := by
  let i := index side (realCoord 1 (slot 1))
  have outside : keepFirst side ((layout side).dataInput i) = false := by
    have inside : ((layout side).dataInput i).val < dataWidth side := i.isLt
    rw [keepFirst,dif_pos inside]
    have eq : (⟨((layout side).dataInput i).val,inside⟩ : Fin (dataWidth side)) = i := Fin.ext rfl
    rw [eq]
    simp [i,group,real_group]
  have active : firstInput (literal slot negative) ((layout side).dataInput i) ≠ 0 := by
    rw [data_read]
    have incl : i ∈ (literalSupport slot negative).map (index side).toEmbedding :=
      Finset.mem_map.mpr ⟨_,real_support slot negative 1,rfl⟩
    simp only [literal,indicator,if_pos incl]
    decide
  exact QuarticMask.active_clause_moves _ _ _ outside active

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticCoreProjection

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceRead
open QuarticCoreCoordinates
open QuarticSliceCoefficients

variable {side : ℕ}

theorem corePart_read (x : Data side) (i : DataIndex side) :
    corePart side x (index side i) = if hasCore i then x (index side i) else 0 := by
  rw [corePart,QuarticMask.project_read,(index side).symm_apply_apply]

theorem auxPart_read (x : Data side) (i : DataIndex side) :
    auxPart side x (index side i) = if hasCore i then 0 else x (index side i) := by
  change (x + (QuarticMask.project (fun j => hasCore ((index side).symm j))) x) (index side i) = _
  rw [QuarticMask.complement_read,(index side).symm_apply_apply]

theorem core_vectors_off (v : Group → FieldAt side)
    (i : Pair ⊕ (Pair × Bool × Fin (side+1))) : coreVectors v (index side (.inr i)) = 0 := by
  rw [coreVectors,Finset.sum_apply]
  exact Finset.sum_eq_zero fun g _ => (read_core g (.inr i) (v g)).trans rfl

def values (x : Data side) (g : Group) : FieldAt side :=
  coordinates (side+1) (Nat.succ_ne_zero side) (fun i => x (index side (.inl (g,i))))

theorem values_read (x : Data side) (g : Group) (i : Fin (side+1)) :
    (coreBasis side).dualBasis i (values x g) = x (index side (.inl (g,i))) := by
  rw [Module.Basis.dualBasis_apply]
  exact congrFun ((coreBasis side).equivFun.apply_symm_apply _) i

theorem corePart_values (x : Data side) : corePart side x = coreVectors (values x) := by
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  cases i with
  | inl i =>
    obtain ⟨g,q⟩ := i
    rw [core_vectors_read,values_read,corePart_read]
    rfl
  | inr i =>
    rw [core_vectors_off,corePart_read]
    rfl

theorem literal_core {side : ℕ} (slot : Slot side) (negative : Bool) :
    coreVectors (values (QuarticLiteralDirection.literal slot negative)) = QuarticLiteralDirection.literal slot negative := by
  rw [← corePart_values]
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  rw [corePart_read]
  cases i with
  | inl i => rfl
  | inr i =>
    have absent : (.inr i : DataIndex side) ∉ literalSupport slot negative := by
      intro has
      rcases Finset.mem_union.mp has with real | tag
      · obtain ⟨g,_,equal⟩ := Finset.mem_image.mp real
        cases equal
      · have inside : (.inr i : DataIndex side) ∈ polarityTags side := by
          cases negative <;> simp at tag
          exact tag
        obtain ⟨g,_,equal⟩ := Finset.mem_image.mp inside
        cases equal
    change 0 = indicator ((literalSupport slot negative).map (index side).toEmbedding) (index side (.inr i))
    have not_mapped : index side (.inr i) ∉ (literalSupport slot negative).map (index side).toEmbedding := by
      intro seen
      obtain ⟨h,member,equal⟩ := Finset.mem_map.mp seen
      exact absent ((index side).injective equal ▸ member)
    simp only [indicator,if_neg not_mapped]

theorem literal_nonzero (slot : Slot side) (negative : Bool) (g : Group) :
    values (QuarticLiteralDirection.literal slot negative) g ≠ 0 := by
  intro zero
  have at_coord := values_read (QuarticLiteralDirection.literal slot negative) g (slot g).castSucc
  rw [zero,map_zero] at at_coord
  have mem : index side (realCoord g (slot g)) ∈ (literalSupport slot negative).map (index side).toEmbedding :=
    Finset.mem_map.mpr ⟨_,real_support slot negative g,rfl⟩
  change 0 = indicator ((literalSupport slot negative).map (index side).toEmbedding) (index side (realCoord g (slot g))) at at_coord
  rw [indicator,if_pos mem] at at_coord
  exact (by decide : (0 : Bit) ≠ 1) at_coord

end RSGPaper.QuarticCoreProjection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticTensorSupport

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticDataTensor
open QuarticCoreProjection
open QuarticCoreCoordinates

variable {side : ℕ}

def part (side : ℕ) (isCore : Bool) : Data side →ₗ[Bit] Data side :=
  if isCore then corePart side else auxPart side

theorem part_basis (isCore : Bool) (i : DataIndex side) :
    part side isCore (named i) = if hasCore i = isCore then named i else 0 := by
  funext j
  obtain ⟨q,rfl⟩ := (index side).surjective j
  by_cases same : q = i
  · subst q
    cases isCore <;> cases present : hasCore i <;> simp [part, corePart_read, auxPart_read, read_named,present]
  · have zero : named i (index side q) = 0 := by
      rw [read_named,if_neg (Ne.symm same)]
    by_cases selected : hasCore i = isCore <;>
      cases isCore <;> simp [part, corePart_read, auxPart_read,zero,selected]

end RSGPaper.QuarticTensorSupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

noncomputable section

namespace RSGPaper.QuarticContractedHyperplane

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticCoreProjection
open QuarticCoreCoordinates
open QuarticCoreHyperplane
open QuarticDataTensor

variable {side : ℕ}

theorem literal_membership (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (slot : Slot side) (negative : Bool) (x : Data side) :
    let u := QuarticLiteralDirection.literal slot negative
    x ∈ contracted p u ↔ dot u x = 0 ∧ auxPart side x ∈ contracted p u := by
  let u := QuarticLiteralDirection.literal slot negative
  change x ∈ contracted p u ↔ dot u x = 0 ∧ auxPart side x ∈ contracted p u
  simpa only [u,literal_core slot negative] using
    membership p degree weight entries (values u) (literal_nonzero slot negative) x

end RSGPaper.QuarticContractedHyperplane

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticTripleRows

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticTripleGuard
open QuarticNativeCorrection

variable {m k : ℕ}

theorem dataSlope_read (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k) (a x : Position m) :
    dataSlope P c a x = scalar (P a) (gradient c) (P x) := by
  simp only [dataSlope,dotLinear_read,QuarticJointGuards.delta,map_add,scalar,dot_right_add]

theorem dataSlope_affine (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k)
    (degree : ∀ S, 4 < S.card → c S = 0) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (a : Position m) (projection : P a = e i+e j+e l) (x : Position m) :
    dataSlope P c a x = c {l,j,i} + (linearRow c i j l).comp P x := by
  rw [dataSlope_read,projection,triple_affine_row c degree ij il jl]
  simp [linearRow,smul_eq_mul]

/-- The fixed affine part of a triple derivative can be imposed by an explicit joint row. -/
theorem explicit_constraint (M : Cube m →ₗ[Bit] Cube m) (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k)
    (degree : ∀ S, 4 < S.card → c S = 0) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (a : Position m) (high : a.2.2 = 1) (projection : P a = e i+e j+e l) :
    Constraint M P a (QuarticGuardRows.explicitRow ((linearRow c i j l).comp P)) (c {l,j,i}) c := by
  let θ := (linearRow c i j l).comp P
  have affine (x : Position m) : dataSlope P c a x = c {l,j,i} + θ x :=
    dataSlope_affine P c degree ij il jl a projection x
  have alternating := QuarticJointGuards.linear_part_alternating a (fun p => gradient c (P p))
    (dotLinear (P a)) (c {l,j,i}) θ affine
  let ρ := QuarticGuardRows.explicitRow θ
  have read := QuarticGuardRows.explicit_row_read a high θ alternating
  intro x
  change dataSlope P c a x + ρ (QuarticJointGuards.delta a (profile M) x) = _
  rw [affine]
  change c {l,j,i} + θ x + ρ (profile M (x+a)+profile M x) = _
  rw [canonical_difference,map_add,read]
  calc
    _ = c {l,j,i}+ρ (profile M a)+(θ x+θ x) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero,ρ,θ]

/-- Equal guarded triple slopes recover the cubic entry and all quartic entries extending it. -/
theorem forced_coefficients (M : Cube m →ₗ[Bit] Cube m) (P : Position m →ₗ[Bit] Cube k)
    (onto : Function.Surjective P) (c c₀ : Coefficients k) {i j l : Fin k}
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (a : Position m) (projection : P a = e i+e j+e l)
    (ρ : Position m →ₗ[Bit] Bit) (constant : Bit)
    (fixed : Constraint M P a ρ constant c₀) (actual : Constraint M P a ρ constant c) :
    c {l,j,i} = c₀ {l,j,i} ∧ ∀ q, q ≠ i → q ≠ j → q ≠ l → c {l,j,i,q} = c₀ {l,j,i,q} := by
  have equals (x : Position m) : dataSlope P c a x = dataSlope P c₀ a x :=
    add_right_cancel ((actual x).trans (fixed x).symm)
  have evals : eval (tripleCoefficients c i j l) = eval (tripleCoefficients c₀ i j l) := by
    funext y
    obtain ⟨x,rfl⟩ := onto y
    have same := equals x
    rw [dataSlope_read,dataSlope_read,projection,triple_row_eval,triple_row_eval] at same
    exact same
  have coeffs := eval_injective k evals
  constructor
  · have zero := congrFun coeffs ∅
    rw [triple_coeff_read c ij il jl,triple_coeff_read c₀ ij il jl] at zero
    simpa using zero
  · intro q qi qj ql
    have one := congrFun coeffs {q}
    rw [triple_coeff_read c ij il jl,triple_coeff_read c₀ ij il jl] at one
    simpa [Ne.symm qi,Ne.symm qj,Ne.symm ql] using one

end RSGPaper.QuarticTripleRows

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

theorem read_surjective (side : ℕ) : Function.Surjective (read side) :=
  fun x => ⟨lift side x,lift_at side x⟩

theorem reads_a {side : ℕ} (x : Data side) : read side (a x) = x := by
  funext i
  exact data_read x i

theorem reads_b {side : ℕ} (x : Data side) :
    read side (b x) = QuarticClauseBit.excludeGroup (group side) 0 x := by
  funext i
  rw [read_at]
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) (b x).1).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by rw [complement_firstBlock]; simp [splitCube]

end RSGPaper.QuarticProjectedData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticCanonicalData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData

variable {side : ℕ}

theorem coord_partial (p : Coefficients (dataWidth side)) (i j : Fin (dataWidth side)) :
    partialDirection j (coordinate (gradient p) i) = eval (derivative j (derivative i p)) := by
  funext x
  exact (derivative_eval j (derivative i p) x).symm

theorem partial_same_group (p : Coefficients (dataWidth side))
    (supported : ∀ S, p S ≠ 0 → Set.InjOn (group side) (S : Set (Fin (dataWidth side))))
    (i j : Fin (dataWidth side)) (same : group side i = group side j) :
    partialDirection j (coordinate (gradient p) i) = 0 := by
  have vanishes : derivative j (derivative i p) = 0 := by
    funext S
    by_cases h : j ∈ S
    · simp [derivative,h]
    · rw [derivative,if_neg h]
      by_cases inside : i ∈ insert j S
      · simp [derivative,inside]
      · rw [derivative,if_neg inside]
        change p (insert i (insert j S)) = 0
        by_contra nonzero
        have forced := supported _ nonzero (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self j S)) same
        exact inside (forced.symm ▸ Finset.mem_insert_self j S)
  rw [coord_partial,vanishes]
  funext x
  simp [eval]

theorem channel_group_support (weight : Slot side → Bit) (S : Finset (Fin (dataWidth side)))
    (nonzero : QuarticSliceCoefficients.potential weight S ≠ 0) :
    Set.InjOn (group side) (S : Set (Fin (dataWidth side))) := by
  let T := S.map (QuarticSliceCoefficients.index side).symm.toEmbedding
  have h := (QuarticSliceCoefficients.allowed_support weight T nonzero).2
  intro i hi j hj same
  apply (QuarticSliceCoefficients.index side).symm.injective
  exact h (Finset.mem_map.mpr ⟨i,hi,rfl⟩) (Finset.mem_map.mpr ⟨j,hj,rfl⟩) same

end RSGPaper.QuarticCanonicalData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticFreeEntries

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead

variable {side : ℕ}

theorem real_index (g : Group) (i : Fin side) : IsReal (realCoord g i) := i.isLt

theorem real_support_all (slot : Slot side) (i : DataIndex side) (inside : i ∈ realSupport slot) : IsReal i := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp inside
  exact real_index g (slot g)

theorem real_at_group (i : DataIndex side) (h : IsReal i) :
    ∃ j : Fin side, i = realCoord (dataGroup i) j := by
  cases i with
  | inl pair =>
    obtain ⟨g,j⟩ := pair
    refine ⟨⟨j.val,h⟩,?_⟩
    congr 2
  | inr other => exact h.elim

theorem four_real_are_slot (T : Finset (DataIndex side)) (four : T.card = 4)
    (different : Set.InjOn dataGroup (T : Set (DataIndex side))) (real : ∀ i ∈ T, IsReal i) :
    ∃ slot : Slot side, T = realSupport slot := by
  classical
  have all_groups : T.image dataGroup = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn different,four]
    decide
  have has (g : Group) : ∃ j : Fin side, realCoord g j ∈ T := by
    have inside : g ∈ T.image dataGroup := all_groups.symm ▸ Finset.mem_univ _
    obtain ⟨i,member,addr⟩ := Finset.mem_image.mp inside
    obtain ⟨j,where_i⟩ := real_at_group i (real i member)
    rw [addr] at where_i
    exact ⟨j,where_i ▸ member⟩
  choose slot present using has
  refine ⟨slot,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro i inside
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp inside
    exact present g
  · rw [four,realSupport_card]

theorem nonreal_independent (T : Finset (DataIndex side)) (not_all : ¬ ∀ i ∈ T, IsReal i)
    (w w' : Slot side → Bit) :
    channelCoefficients w T = channelCoefficients w' T := by
  have none : ∀ s : Slot side, realSupport s ≠ T := by
    intro s eq
    apply not_all
    intro i inside
    rw [← eq] at inside
    exact real_support_all _ i inside
  rw [channelCoefficients,channelCoefficients,real_vanishes w none,real_vanishes w' none]

theorem entries (p : Potential side)
    (group_ok : ∀ T : Finset (Fin (dataWidth side)),
      p T ≠ 0 → Set.InjOn (QuarticLiteralDirection.group side) (T : Set (Fin (dataWidth side))))
    (agrees : ∀ T : Finset (DataIndex side), T.card = 4 → Set.InjOn dataGroup (T : Set (DataIndex side)) →
      (¬ ∀ i ∈ T, IsReal i) → p (T.map (index side).toEmbedding) = channelCoefficients 0 T) :
    QuarticEntries p (weightOf p) := by
  classical
  intro T four
  by_cases unique : Set.InjOn dataGroup (T : Set (DataIndex side))
  · by_cases yes : ∀ i ∈ T, IsReal i
    · obtain ⟨slot,rfl⟩ := four_real_are_slot T four unique yes
      rw [slot_read]
      rfl
    · rw [agrees T four unique yes,nonreal_independent T yes 0 (weightOf p)]
  · have lhs : p (T.map (index side).toEmbedding) = 0 := by
      by_contra nz
      apply unique
      intro i hi j hj same
      apply (index side).injective
      apply group_ok _ nz
      · exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
      · exact Finset.mem_map.mpr ⟨j,hj,rfl⟩
      · simpa [QuarticLiteralDirection.group] using same
    have rhs : channelCoefficients (weightOf p) T = 0 := by
      by_contra nz
      exact unique (allowed_support (weightOf p) T nz).2
    rw [lhs,rhs]

end RSGPaper.QuarticFreeEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticAuxTensor

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead
open QuarticCoreProjection
open QuarticTensorSupport
open QuarticCoreHyperplane
open QuarticFreeEntries

variable {side : ℕ}

theorem form_agrees_of_basis (p q : Potential side) (pBound : HomogeneousBound p) (qBound : HomogeneousBound q)
    (A B C D : Data side →ₗ[Bit] Data side)
    (helpers : ∀ i j l r,
      form p (A (e i)) (B (e j)) (C (e l)) (D (e r)) =
        form q (A (e i)) (B (e j)) (C (e l)) (D (e r)))
    (a b c d : Data side) :
    form p (A a) (B b) (C c) (D d) = form q (A a) (B b) (C c) (D d) := by
  have last (i j l) :
      (secondForm p pBound (A (e i)) (B (e j)) (C (e l))).comp D =
        (secondForm q qBound (A (e i)) (B (e j)) (C (e l))).comp D := by
    apply linear_ext
    intro r
    change form p (A (e i)) (D (e r)) (B (e j)) (C (e l)) =
      form q (A (e i)) (D (e r)) (B (e j)) (C (e l))
    exact (form_cycle_inputs p _ _ _ _).symm.trans ((helpers i j l r).trans (form_cycle_inputs q _ _ _ _))
  have third (i j) :
      (secondForm p pBound (A (e i)) (B (e j)) (D d)).comp C =
        (secondForm q qBound (A (e i)) (B (e j)) (D d)).comp C := by
    apply linear_ext
    intro l
    change form p (A (e i)) (C (e l)) (B (e j)) (D d) =
      form q (A (e i)) (C (e l)) (B (e j)) (D d)
    rw [form_swap_inputs p,form_swap_inputs q,form_cycle_inputs p,form_cycle_inputs q]
    exact DFunLike.congr_fun (last i j l) d
  have second (i) :
      (secondForm p pBound (A (e i)) (C c) (D d)).comp B =
        (secondForm q qBound (A (e i)) (C c) (D d)).comp B := by
    apply linear_ext
    intro j
    change form p (A (e i)) (B (e j)) (C c) (D d) = form q (A (e i)) (B (e j)) (C c) (D d)
    rw [form_swap_inputs p,form_swap_inputs q]
    exact DFunLike.congr_fun (third i j) c
  have first : (firstForm p (B b) (C c) (D d)).comp A = (firstForm q (B b) (C c) (D d)).comp A := by
    apply linear_ext
    intro i
    exact DFunLike.congr_fun (second i) b
  exact DFunLike.congr_fun first a

def AgreeOnAux (p q : Potential side) : Prop :=
  ∀ S : Finset (Fin (dataWidth side)), S.card = 4 →
    ∀ i ∈ S, hasCore ((index side).symm i) = false → p S = q S

theorem aux_basis_agree (p q : Potential side) (agree : AgreeOnAux p q) (i j l r : Fin (dataWidth side))
    (aux : hasCore ((index side).symm i) = false) :
    form p (e i) (e j) (e l) (e r) = form q (e i) (e j) (e l) (e r) := by
  rw [basis_entry,basis_entry]
  split
  · rename_i different
    obtain ⟨ij,il,ir,jl,jr,lr⟩ := different
    apply agree {i,r,l,j} _ i (Finset.mem_insert_self _ _) aux
    rw [Finset.card_insert_of_notMem (by simp [ij,il,ir]),
      Finset.card_insert_of_notMem (by simp [Ne.symm lr,Ne.symm jr]),
      Finset.card_insert_of_notMem (by simp [Ne.symm jl]),Finset.card_singleton]
  · rfl

theorem aux_tensor_agree (p q : Potential side) (pBound : HomogeneousBound p) (qBound : HomogeneousBound q)
    (agree : AgreeOnAux p q) (a b c : Data side) :
    auxPart side (tensor p a b c) = auxPart side (tensor q a b c) := by
  have row_agrees : ∀ i j l r : Fin (dataWidth side),
    form p (auxPart side (e i)) (e j) (e l) (e r) =
      form q (auxPart side (e i)) (e j) (e l) (e r) := by
    intro i j l r
    obtain ⟨ı,rfl⟩ := (index side).surjective i
    rw [show auxPart side (e (index side ı)) = if hasCore ı = false then e (index side ı) else 0 from
      part_basis false ı]
    split
    · rename_i aux
      apply aux_basis_agree p q agree
      simpa using aux
    · exact (map_zero (firstForm p _ _ _)).trans (map_zero (firstForm q _ _ _)).symm
  have extended := form_agrees_of_basis p q pBound qBound (auxPart side) LinearMap.id LinearMap.id LinearMap.id row_agrees
  funext i
  obtain ⟨j,rfl⟩ := (index side).surjective i
  rw [auxPart_read,auxPart_read]
  cases present : hasCore j
  · have basis := extended (named j) a b c
    have kept : auxPart side (named j) = named j := by rw [← show part side false = auxPart side from rfl,part_basis,if_pos present]
    change form p (auxPart side (named j)) a b c = form q (auxPart side (named j)) a b c at basis
    rw [kept] at basis
    unfold form named at basis
    rw [dot_basis,dot_basis] at basis
    simpa only [present,Bool.false_eq_true,if_false] using basis
  · rfl

theorem prescribed_agrees (p q : Potential side) (wp wq : Slot side → Bit)
    (hp : QuarticEntries p wp) (hq : QuarticEntries q wq) : AgreeOnAux p q := by
  intro S four i inside aux
  let T := S.map (index side).symm.toEmbedding
  have card : T.card = 4 := (Finset.card_map _).trans four
  have rewrite : T.map (index side).toEmbedding = S := by
    simp [T,Finset.map_map]
  have diff : ¬ ∀ x ∈ T, IsReal x := by
    intro all
    have witness : (index side).symm i ∈ T := Finset.mem_map.mpr ⟨i,inside,rfl⟩
    have real := all _ witness
    cases h : (index side).symm i
    · simp [h,hasCore] at aux
    · simp [h,IsReal] at real
  rw [← rewrite,hp T card,hq T card,nonreal_independent T diff wp wq]

private theorem generated_images {A V W : Type} [AddCommGroup V] [Module Bit V]
    [AddCommGroup W] [Module Bit W] (L : V →ₗ[Bit] W) (f g : A → A → V)
    (agree : ∀ b c, L (f b c) = L (g b c)) :
    (Submodule.span Bit {z | ∃ b c, z = f b c}).map L =
      (Submodule.span Bit {z | ∃ b c, z = g b c}).map L := by
  let generate (t : A → A → V) : Set V := {z | ∃ b c, z = t b c}
  have images : L '' generate f = L '' generate g := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨_,⟨b,c,rfl⟩,rfl⟩
      exact ⟨g b c,⟨b,c,rfl⟩,(agree b c).symm⟩
    · rintro ⟨_,⟨b,c,rfl⟩,rfl⟩
      exact ⟨f b c,⟨b,c,rfl⟩,agree b c⟩
  change (Submodule.span Bit (generate f)).map L = (Submodule.span Bit (generate g)).map L
  rw [Submodule.map_span,Submodule.map_span,images]

theorem contracted_images (p q : Potential side) (pBound : HomogeneousBound p) (qBound : HomogeneousBound q)
    (agree : AgreeOnAux p q) (u : Data side) :
    (contracted p u).map (auxPart side) = (contracted q u).map (auxPart side) :=
  generated_images (auxPart side) (tensor p u) (tensor q u) (aux_tensor_agree p q pBound qBound agree u)

end RSGPaper.QuarticAuxTensor

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticGradedScore

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree

variable {k : ℕ}

theorem eval_origin (p : Coefficients k) : eval p 0 = p ∅ := by
  have e : indicator (∅ : Finset (Fin k)) = 0 := by funext i; simp [indicator]
  simpa only [e,Finset.powerset_empty,Finset.sum_singleton] using eval_indicator p ∅

end RSGPaper.QuarticGradedScore

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticAuxJoint

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead (Potential canonical_degree canonical_entries QuarticEntries)
open QuarticCoreProjection
open QuarticCoreHyperplane
open QuarticDataTensor
open QuarticAuxTensor
open QuarticAuxSlope
open QuarticLiteralDirection

variable {side : ℕ}

theorem determines_aux (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (u : Data side)
    (is_literal : ∃ slot : Slot side, ∃ sign, u = literal slot sign)
    (guards : ∀ (ℓ : Data side →ₗ[Bit] Bit) (annihilates : Ann u ℓ) (x : Position side),
      measured p u ℓ (QuarticProjectedData.read side x) +
        row u ℓ annihilates (QuarticJointGuards.delta (a u) (firstProfile side) x) = 0) :
    auxPart side (QuarticJointGuards.delta u (gradient p) (QuarticProjectedData.read side (b u))) ∈
      contracted p u := by
  let x := QuarticJointGuards.delta u (gradient p) (QuarticProjectedData.read side (b u))
  have first : QuarticJointGuards.delta (a u) (firstProfile side) (b u) = 0 := by
    calc
      _ = firstProfile side (a u)+QuarticFirstPolar.polar (a u) (b u) :=
        QuarticNativeCorrection.canonical_difference (mask side) (a u) (b u)
      _ = _ := by rw [first_offset,QuarticCayley.double]
  have target : auxPart side x ∈ auxiliarySpan u := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (auxiliarySpan u) (auxPart side x)).mp
    intro ℓ membership
    have vanishes : Ann u ℓ := (Submodule.mem_dualAnnihilator (W := auxiliarySpan u) ℓ).mp membership
    have there := guards ℓ vanishes (b u)
    rwa [first,map_zero,add_zero] at there
  have image_eq : auxiliarySpan u = (contracted p u).map (auxPart side) :=
    contracted_images (model side) p (canonical_degree 0) degree
      (prescribed_agrees (model side) p 0 weight (canonical_entries 0) entries) u
  rw [image_eq] at target
  obtain ⟨y,y_contract,same⟩ := target
  obtain ⟨slot,sign,rfl⟩ := is_literal
  exact same ▸ ((QuarticContractedHyperplane.literal_membership p degree weight entries slot sign y).mp y_contract).2

end RSGPaper.QuarticAuxJoint

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticSecondCorrection

open BooleanMonomials
open QuarticChannelLayout
open QuarticNativeSecond
open QuarticSecondPolar
open QuarticNativeCorrection
open QuarticGaugeCoordinates

variable {F : Type} [Field F] [CharP F 2] [Algebra Bit F]

theorem native_origin (data : ℕ) : QuarticNativeSecond.profile data 0 = 0 := by
  unfold QuarticNativeSecond.profile QuarticSecondProfile.native
  rw [map_zero,QuarticSecondProfile.origin,map_zero]

theorem polar_diag (data : ℕ) (a : Native data) : nativePolar data a a = 0 := by
  have base := canonical_difference data a a
  unfold QuarticJointGuards.delta at base
  rw [QuarticCayley.double,native_origin,zero_add] at base
  exact add_left_cancel (base.symm.trans (add_zero _).symm)

theorem polar_comm (data : ℕ) (a b : Native data) : nativePolar data a b = nativePolar data b a := by
  have read (x y : Native data) : nativePolar data x y = QuarticNativeSecond.profile data (y+x) +
      QuarticNativeSecond.profile data y + QuarticNativeSecond.profile data x := by
    have h := canonical_difference data x y
    unfold QuarticJointGuards.delta at h
    rw [h]
    calc
      _ = nativePolar data x y + (QuarticNativeSecond.profile data x + QuarticNativeSecond.profile data x) := by
        rw [QuarticCayley.double,add_zero]
      _ = _ := by abel
  rw [read a b,read b a,add_comm b a]
  abel

theorem correction (data : ℕ) (f : Native data → Native data)
    (origin : f 0 = 0)
    (offsets : ∀ a x, scalarNative a f x = scalarNative a (QuarticNativeSecond.profile data) 0) :
    ∃ L : Native data →ₗ[Bit] Native data,
      (∀ a, QuarticFirstPolar.pairing a (L a) = 0) ∧ ∀ x, f x = QuarticNativeSecond.profile data x + L x := by
  exact native_correction f (QuarticNativeSecond.profile data)
    (fun a x => (offsets a x).trans (offsets a 0).symm) (QuarticNativeSecond.stable data)
    (origin.trans (native_origin data).symm) (fun a => offsets a 0)

theorem corrected_difference (data : ℕ) (f : Native data → Native data) (L : Native data →ₗ[Bit] Native data)
    (repr : ∀ x, f x = QuarticNativeSecond.profile data x + L x) (a x : Native data) :
    QuarticJointGuards.delta a f x = f a + nativePolar data a x := by
  unfold QuarticJointGuards.delta
  rw [repr (x+a),repr x,repr a,map_add]
  calc
    _ = (QuarticNativeSecond.profile data (x+a)+QuarticNativeSecond.profile data x)+L a + (L x+L x) := by abel
    _ = _ := by
      rw [QuarticCayley.double,add_zero]
      have base := canonical_difference data a x
      unfold QuarticJointGuards.delta at base
      rw [base]
      abel

end RSGPaper.QuarticSecondCorrection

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

theorem pure_at_root (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤) (nonempty : ∀ j, (R.geometry j).Nonempty)
    (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤) (root : g 0 = 0) :
    ∃ f : Profiles d r, Pure g f ∧ ∀ i, f i 0 = 0 := by
  obtain ⟨shift,f,shape⟩ := action_shape R g keeps spans nonempty rows_span
  have read (x : Vertex d r) (i : Factor) :
      ((g x).1 i,(g x).2 i) = (x.1 i+shift i,x.2 i+f i (x.1 i)) := by
    have h := shape (assemble.symm x) i
    rw [coordinateAction,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply] at h
    exact h
  have pure (i : Factor) : shift i = 0 := by
    have h := congrArg Prod.fst (read 0 i)
    rw [root] at h
    change 0 = 0 + shift i at h
    simpa using h.symm
  have origin (i : Factor) : f i 0 = 0 := by
    have h := congrArg Prod.snd (read 0 i)
    rw [root] at h
    change 0 = 0 + f i 0 at h
    simpa using h.symm
  refine ⟨f,⟨fun x => funext fun i => ?_,fun x i => congrArg Prod.snd (read x i)⟩,origin⟩
  simpa only [pure i,add_zero] using congrArg Prod.fst (read x i)

theorem active_marker (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (f : Profiles d r)
    (pure : Pure g f) (origin : ∀ i, f i 0 = 0)
    (moves : ∀ x, (baseGraph (palette R)).Adj 0 x → g x ≠ x) : f marker 1 (0 : Fin 1) = 1 := by
  let vertex : Vertex d r := (binaryGeometry false,0)
  have fits : Matches R vertex (.binary false) := ⟨trivial,rfl,fun _ _ => rfl⟩
  have adjacent : (baseGraph (palette R)).Adj 0 vertex := by
    change ∃ k, classify R (0+vertex) = some k
    rw [zero_add]
    exact classify_of_match R vertex _ fits
  have nonzero : f marker 1 (0 : Fin 1) ≠ 0 := by
    intro vanishes
    apply moves vertex adjacent
    refine Prod.ext (pure.fixes_positions vertex) (funext fun i => ?_)
    rw [pure.label]
    change 0 + f i (binaryGeometry false i) = 0
    rw [zero_add]
    by_cases same : i = marker
    · subst i
      rw [binary_at]
      funext k
      have index : k = 0 := Subsingleton.elim _ _
      change f marker 1 k = 0
      rwa [index]
    · rw [binary_away false i same,origin]
  have bit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  exact (bit _).resolve_left nonzero

theorem guard_equation (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (f : Profiles d r) (pure : Pure g f) (origin : ∀ i, f i 0 = 0) (marked : f marker 1 (0 : Fin 1) = 1)
    (j : Channel) (copy : Bool) (a : Pos (d j)) (used : a ≠ 0)
    (ℓ : Lab (r j) →ₗ[Bit] Bit) (c : Bit) (listed : (ℓ,c) ∈ R.guardRows j copy a) (p : Pos (d j)) :
    ℓ (f (primary j copy) (p+a) + f (primary j copy) p) = c := by
  let i := primary j copy
  let s : Step d := .guard j copy a
  let x : Vertex d r := (primaryGeometry j copy p,0)
  let y : Vertex d r := (primaryGeometry j copy p+position R s,0)
  have fits : Matches R (x+y) s := by
    refine ⟨used,?_,?_⟩
    · exact (QuarticCayley.cancel_twice (primaryGeometry j copy p) (position R s)).symm
    · intro k _
      change (0 : Lab (width r k)) + 0 = 0
      exact add_zero _
  have raw_equal := ((classify_color R _ _).mp (by
    show classify R (g x+g y) = classify R (x+y)
    exact keeps x y)).symm
  have same := same_rows R (x+y) (g x+g y) s fits raw_equal
  change (R.guardRows j copy a).map (fun row => row.1 ((x+y).2 i) + row.2 * (x+y).2 marker (0 : Fin 1)) =
    (R.guardRows j copy a).map (fun row => row.1 ((g x+g y).2 i) + row.2 * (g x+g y).2 marker (0 : Fin 1)) at same
  have value := map_member same (ℓ,c) listed
  have at_i : position R s i = a := by
    change QuarticGraphSteps.guard R.high j copy a i = a
    simp [QuarticGraphSteps.guard,i,Pi.add_apply,Pi.smul_apply]
  have at_marker : position R s marker = 1 := guards_marker R.high j copy a
  have label_i : (g x+g y).2 i = f i p + f i (p+a) := by
    change (g x).2 i + (g y).2 i = _
    rw [pure.label,pure.label]
    change (0+f i (primaryGeometry j copy p i)) +
      (0+f i (primaryGeometry j copy p i+position R s i)) = _
    rw [at_i]
    simp [i]
  have label_marker : (g x+g y).2 marker (0 : Fin 1) = 1 := by
    change ((g x).2 marker + (g y).2 marker) (0 : Fin 1) = _
    rw [pure.label,pure.label]
    change ((0+f marker (primaryGeometry j copy p marker)) +
      (0+f marker (primaryGeometry j copy p marker+position R s marker))) (0 : Fin 1) = _
    rw [at_marker]
    simp [origin,marked]
  change ℓ (0+0) + c * ((0 : Lab 1)+0) (0 : Fin 1) =
    ℓ ((g x+g y).2 i) + c * (g x+g y).2 marker (0 : Fin 1) at value
  simp only [zero_add,map_zero,Pi.zero_apply,mul_zero, label_i,label_marker,mul_one] at value
  rw [add_comm (f i (p+a))]
  exact add_right_cancel (value.symm.trans (QuarticCayley.double c).symm)

end RSGPaper.QuarticRootAction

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

theorem pure_representation (g : Equiv.Perm (Vertex d r)) (f : Profiles d r) (pure : Pure g f) :
    g = pureAut f := by
  apply Equiv.ext
  intro x
  exact Prod.ext (pure.fixes_positions x) (funext fun i => pure.label x i)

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
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticGenerators

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticRootAction
open QuarticProfileKernel
open QuarticLabelAction
open QuarticPaletteGeometry
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem position_zero : positionTranslation (r := r) (0 : Positions d) = 1 := by
  apply Equiv.ext
  intro x
  exact zero_add x

theorem pure_zero : pureAut (0 : Profiles d r) = 1 := by
  apply Equiv.ext
  intro x
  exact Prod.ext rfl (add_zero x.2)

theorem pure_add (f g : Profiles d r) : pureAut (f+g) = pureAut f * pureAut g := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · rfl
  · funext i
    change x.2 i+(f i (x.1 i)+g i (x.1 i)) = (x.2 i+g i (x.1 i))+f i (x.1 i)
    abel

end RSGPaper.QuarticGenerators

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticWitnessKernel

open QuarticGraphSteps
open QuarticRootAction
open QuarticProfileKernel
open QuarticGenerators
open QuarticDerivatives

variable {d r : Channel → ℕ}

theorem read_translate {n m : ℕ} (a : Pos n) (f : Profile n m) :
    translate a f = f+delta a f := by
  funext x
  change f (x+a) = f x+(f x+f (x+a))
  rw [QuarticCayley.cancel_twice]

def shifted (a : Positions d) (f : Profiles d r) : Profiles d r :=
  fun i => translate (a i) (f i)

variable {s : Profiles d r}

def admissible (R : Residual s) (f : Profiles d r) : Prop :=
  ∃ ε : Bit, ∀ i, f i + ε • s i ∈ firstReduction (s i) (R.localSpace i) (R.second i)

theorem supported_zero (R : Residual s) : admissible R 0 := by
  refine ⟨0,fun i => ?_⟩
  change (0 : Profile _ _) + (0 : Bit)•s i ∈ _
  rw [zero_smul,add_zero]
  exact Submodule.zero_mem _

theorem supported_add (R : Residual s) (f g : Profiles d r)
    (hf : admissible R f) (hg : admissible R g) : admissible R (f+g) := by
  obtain ⟨ε,hε⟩ := hf
  obtain ⟨η,hη⟩ := hg
  refine ⟨ε+η,fun i => ?_⟩
  change (f i+g i)+(ε+η)•s i ∈ _
  rw [add_smul]
  have eq : (f i+g i)+(ε•s i+η•s i) = (f i+ε•s i)+(g i+η•s i) := by abel
  rw [eq]
  exact (firstReduction (s i) (R.localSpace i) (R.second i)).add_mem (hε i) (hη i)

theorem reduce_stable (R : Residual s) (i : Factor) (a : Pos (width d i))
    (g : Profile (width d i) (width r i))
    (inside : g ∈ firstReduction (s i) (R.localSpace i) (R.second i)) :
    translate a g ∈ firstReduction (s i) (R.localSpace i) (R.second i) := by
  obtain ⟨b,hb⟩ := inside
  refine ⟨b,?_⟩
  have derivative : delta a (delta b (s i)) ∈ R.localSpace i :=
    R.second i (Submodule.subset_span ⟨(a,b),rfl⟩)
  have translated := R.stable i a _ hb
  rw [map_add,read_translate a (delta b (s i))] at translated
  have combined := (R.localSpace i).add_mem translated derivative
  have eq : translate a g + (delta b (s i)+delta a (delta b (s i)))+delta a (delta b (s i)) =
      translate a g+delta b (s i) := by
    rw [add_assoc,add_assoc,QuarticCayley.double,add_zero]
  exact eq ▸ combined

theorem supported_shift (R : Residual s) (a : Positions d) (f : Profiles d r)
    (hf : admissible R f) : admissible R (shifted a f) := by
  obtain ⟨ε,h⟩ := hf
  refine ⟨ε,fun i => ?_⟩
  let D := firstReduction (s i) (R.localSpace i) (R.second i)
  have shifted_mem : translate (a i) (f i+ε•s i) ∈ D := reduce_stable R i (a i) _ (h i)
  have derivative : ε•delta (a i) (s i) ∈ D :=
    D.smul_mem _ (first_in_reduction (s i) (R.localSpace i) (R.second i) (a i))
  have both := D.add_mem shifted_mem derivative
  rw [map_add,map_smul,read_translate (a i) (s i),smul_add,add_assoc,add_assoc,
    QuarticCayley.double,add_zero] at both
  exact both

theorem supported_constants (R : Residual s) (v : Labels r) :
    admissible R (fun i _ => v i) := by
  refine ⟨0,fun i => ⟨0,?_⟩⟩
  rw [zero_smul,add_zero,delta_zero_direction,add_zero]
  exact R.constants i (v i)

theorem supported_root (R : Residual s) : admissible R s := by
  refine ⟨1,fun i => ?_⟩
  rw [one_smul,QuarticCayley.double]
  exact Submodule.zero_mem _

theorem representation (R : Residual s) (f : Profiles d r) (inside : admissible R f) :
    ∃ ε : Bit, ∀ i, ∃ b : Pos (width d i), ∃ h ∈ R.localSpace i,
      f i = ε•s i+delta b (s i)+h := by
  obtain ⟨ε,proof⟩ := inside
  refine ⟨ε,fun i => ?_⟩
  obtain ⟨b,h⟩ := proof i
  refine ⟨b,(f i+ε•s i)+delta b (s i),h,?_⟩
  calc
    _ = f i + (ε•s i+ε•s i)+(delta b (s i)+delta b (s i)) := by
      rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]
    _ = _ := by abel

def act (a : Positions d) (f : Profiles d r) : Equiv.Perm (Vertex d r) :=
  positionTranslation a * pureAut f

theorem act_apply (a : Positions d) (f : Profiles d r) (x : Vertex d r) :
    act a f x = (x.1+a,x.2+evaluate f x.1) := by
  change (a+x.1,0+(x.2+evaluate f x.1)) = _
  rw [add_comm a,zero_add]

theorem act_mul (a b : Positions d) (f g : Profiles d r) :
    act a f * act b g = act (a+b) (g+shifted b f) := by
  apply Equiv.ext
  intro x
  change act a f (act b g x) = _
  rw [act_apply a f,act_apply b g,act_apply (a+b)]
  apply Prod.ext
  · change x.1+b+a = x.1+(a+b)
    rw [add_assoc,add_comm b a]
  · funext i
    change x.2 i+g i (x.1 i)+f i (x.1 i+b i) = x.2 i+(g i (x.1 i)+f i (x.1 i+b i))
    rw [add_assoc]

theorem act_inv_apply (a : Positions d) (f : Profiles d r) :
    (act a f)⁻¹ = act a (shifted a f) := by
  have shift_twice : shifted a (shifted a f) = f := by
    funext i x
    change f i (x+a i+a i) = f i x
    rw [add_assoc,QuarticCayley.double,add_zero]
  have inverse : act a f * act a (shifted a f) = 1 := by
    rw [act_mul,QuarticCayley.double,QuarticCayley.double]
    simp [act,position_zero,pure_zero]
  exact inv_eq_iff_mul_eq_one.mpr inverse

def support (R : Residual s) : Subgroup (Equiv.Perm (Vertex d r)) where
  carrier := {g | ∃ a f, admissible R f ∧ g = act a f}
  one_mem' := by
    refine ⟨0,0,supported_zero R,?_⟩
    simp [act,position_zero,pure_zero]
  mul_mem' := by
    rintro _ _ ⟨a,f,hf,rfl⟩ ⟨b,g,hg,rfl⟩
    exact ⟨a+b,g+shifted b f,supported_add R _ _ hg (supported_shift R b f hf),act_mul a b f g⟩
  inv_mem' := by
    rintro _ ⟨a,f,hf,rfl⟩
    exact ⟨a,shifted a f,supported_shift R a f hf,act_inv_apply a f⟩

theorem contains_translation (R : Residual s) (x : Vertex d r) :
    QuarticCayley.translation x ∈ support R := by
  refine ⟨x.1,fun i _ => x.2 i,supported_constants R x.2,?_⟩
  apply Equiv.ext
  intro p
  rw [act_apply]
  change (x.1+p.1,x.2+p.2) = (p.1+x.1,p.2+x.2)
  rw [add_comm x.1,add_comm x.2]

theorem contains_root (R : Residual s) : pureAut s ∈ support R := by
  refine ⟨0,s,supported_root R,?_⟩
  simp [act,position_zero]

theorem at_root (R : Residual s) (g : Equiv.Perm (Vertex d r)) (inside : g ∈ support R) (fixes : g 0 = 0) :
    ∃ f, admissible R f ∧ g = pureAut f := by
  obtain ⟨a,f,h,rfl⟩ := inside
  have position : a = 0 := by
    have eq := congrArg Prod.fst fixes
    rw [act_apply] at eq
    simpa using eq
  refine ⟨f,h,?_⟩
  simp [position,act,position_zero]

end RSGPaper.QuarticWitnessKernel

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

theorem encode_decode (f : Profile (posWidth side) (labWidth side)) : encode (decode f) = f := by
  funext x
  simp [decode,encode]

theorem origin_data (w : Slot side → Bit) :
    gradient (QuarticSliceCoefficients.potential w) 0 = 0 := by
  funext i
  change eval (derivative i (QuarticSliceCoefficients.potential w)) 0 = 0
  rw [QuarticGradedScore.eval_origin]
  change QuarticSliceCoefficients.potential w {i} = 0
  by_contra h
  let T := ({i} : Finset (Fin (dataWidth side))).map (index side).symm.toEmbedding
  have sizes := (allowed_support w T h).1
  rw [show T.card = 1 by simp [T]] at sizes
  omega

theorem primary_origin (w : Slot side → Bit) : primaryProfile w 0 = 0 := by
  have h : native w (0 : Position side) = 0 := by
    unfold native QuarticCanonicalData.profile firstProfile
    rw [map_zero,origin_data,QuarticNativeCorrection.profile_origin,QuarticSecondCorrection.native_origin]
    rfl
  rw [primaryProfile,encode,map_zero,h,map_zero]

theorem system_origin (w : Channel → Slot side → Bit) (i : Factor) :
    systemProfile w i 0 = 0 := by
  rcases i with ⟨j,b⟩ | e
  · exact primary_origin (w j)
  · rfl

end RSGPaper.QuarticCanonicalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticCanonicalComparison

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticPrimaryLayout
open QuarticProjectedData
open QuarticFirstPolar
open QuarticFirstCorrection (uAxis)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem read_axis (i : Fin (dataWidth side)) :
    read side (uAxis ((layout side).dataInput i)) = e i := by
  funext j
  rw [read_at]
  change indicator {((layout side).dataInput i)} ((layout side).dataInput j) = indicator {i} j
  by_cases h : i = j
  · subst j
    simp [indicator]
  · have diff : (layout side).dataInput j ≠ (layout side).dataInput i :=
      fun eq => h ((layout side).dataInput.injective eq).symm
    simp [indicator,Ne.symm h,diff]

theorem raw_delta (w : Slot side → Bit) (a x : Pos (posWidth side)) :
    (layout side).label (delta a (primaryProfile w) x) =
      Δ ((layout side).position a) (native w) ((layout side).position x) := by
  have h := congrFun (decode_delta a (primaryProfile w)) ((layout side).position x)
  rw [read_decode] at h
  have same : decode (primaryProfile w) = native w := decode_encode _
  rw [same] at h
  exact h

theorem quad_scalar (w : Slot side → Bit) (a x : Pos (posWidth side)) (which : Bool) :
    quadraticRow (layout side) ((layout side).position a) which (delta a (primaryProfile w) x) =
      quadraticRow (layout side) ((layout side).position a) which (delta a (primaryProfile w) 0) := by
  let A := (layout side).position
  let Q := pairingRow (A a)
  have lhs := raw_delta w a x
  have rhs := raw_delta w a 0
  rw [map_zero] at rhs
  cases which
  · change Q ((layout side).label (delta a (primaryProfile w) x)).2.1 =
      Q ((layout side).label (delta a (primaryProfile w) 0)).2.1
    rw [lhs,rhs]
    exact QuarticNativeCorrection.canonical_stable (mask side) (A a) (A x)
  · change Q ((layout side).label (delta a (primaryProfile w) x)).2.2 =
      Q ((layout side).label (delta a (primaryProfile w) 0)).2.2
    rw [lhs,rhs]
    exact QuarticNativeSecond.stable (dataWidth side) (A a) (A x)

theorem data_scalar (w : Slot side → Bit) (a x : Pos (posWidth side)) (i : Fin (dataWidth side))
    (axis : (layout side).position a = uAxis ((layout side).dataInput i)) :
    QuarticPrimaryLayout.dataRow (layout side) i (delta a (primaryProfile w) x) = 0 := by
  change ((layout side).label (delta a (primaryProfile w) x)).1 i = 0
  rw [raw_delta]
  change Δ ((layout side).position a)
    (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w)) ((layout side).position x) i = 0
  rw [QuarticCanonicalData.profile_delta,axis,read_axis]
  exact congrFun (QuarticCanonicalData.partial_same_group _ (QuarticCanonicalData.channel_group_support w) i i rfl)
    (read side ((layout side).position x))

theorem same_row (w : Slot side → Bit) (a x y : Pos (posWidth side))
    (ℓ : Lab (labWidth side) →ₗ[Bit] Bit) (listed : ℓ ∈ comparisonRows (layout side) a) :
    ℓ (delta a (primaryProfile w) x) = ℓ (delta a (primaryProfile w) y) := by
  classical
  unfold comparisonRows at listed
  rcases List.mem_append.mp listed with q | d
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl
    · exact (quad_scalar w a x false).trans (quad_scalar w a y false).symm
    · exact (quad_scalar w a x true).trans (quad_scalar w a y true).symm
  · obtain ⟨i,_,equal⟩ := List.mem_filterMap.mp d
    split at equal
    · rename_i axis
      obtain rfl := Option.some.inj equal
      exact (data_scalar w a x i axis).trans (data_scalar w a y i axis).symm
    · simp at equal

end RSGPaper.QuarticCanonicalComparison

end

section

set_option autoImplicit false
set_option maxHeartbeats 1660000

noncomputable section

namespace RSGPaper.QuarticSecondJoint

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticSecondCorrection
open QuarticFirstPolar
open QuarticGuardRows
open QuarticJointGuards

theorem row_read {side : ℕ} (j : Data side) (ℓ : Position side →ₗ[Bit] Bit) (x : Position side) :
    row j ℓ (polar (a j) x) = ℓ (nativePolar (dataWidth side) (a j) x) := by
  let θ := ℓ.comp (nativePolar (dataWidth side) (a j))
  have alternating : θ (a j) = 0 := by
    change ℓ (nativePolar _ (a j) (a j)) = 0
    rw [polar_diag,map_zero]
  exact explicit_row_read (a j) rfl θ alternating x

theorem coordinate_rows_separate {side : ℕ} (x y : Position side)
    (rows : ∀ ℓ : Position side →ₗ[Bit] Bit, ℓ x = ℓ y) : x = y := by
  let C := QuarticGaugeCoordinates.coordinates (firstWidth side)
  apply C.injective
  funext i
  exact rows ((LinearMap.proj i).comp C.toLinearMap)

theorem forced_offset {side : ℕ} (j : Data side) (f₂ : Position side → Position side)
    (origin : f₂ 0 = 0)
    (guards : ∀ ℓ : Position side →ₗ[Bit] Bit, ∃ ρ : Position side →ₗ[Bit] Bit,
      (∀ x, ρ (polar (a j) x) = ℓ (nativePolar (dataWidth side) (a j) x)) ∧
      ∀ x, ℓ (QuarticJointGuards.delta (a j) f₂ x) + ρ (QuarticJointGuards.delta (a j) (firstProfile side) x) = 0) :
    f₂ (a j) = nativePolar (dataWidth side) (a j) (b j) := by
  apply coordinate_rows_separate
  intro ℓ
  obtain ⟨ρ,lifted,keeps⟩ := guards ℓ
  have h := keeps 0
  rw [QuarticJointGuards.delta_zero (a j) f₂ origin,
    QuarticJointGuards.delta_zero (a j) (firstProfile side) (QuarticNativeCorrection.profile_origin _),
    first_offset,lifted] at h
  exact add_right_cancel (h.trans (QuarticCayley.double _).symm)

end RSGPaper.QuarticSecondJoint

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticFixedRows

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticFreeEntries
open QuarticTripleRows

variable {side : ℕ}

theorem triple_high (i j l : Fin (dataWidth side)) : (triple side i j l).2.2 = 1 := by
  change (0 : Bit)+1 = 1
  exact zero_add 1

theorem triple_read (i j l : Fin (dataWidth side)) : read side (triple side i j l) = e i+e j+e l := by
  unfold triple
  rw [map_add,lift_at,show read side (0,0,1) = 0 from rfl,add_zero]

theorem canonical (i j l : Fin (dataWidth side)) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    Constraint (mask side) (read side) (triple side i j l) (row i j l)
      ((QuarticSliceCoefficients.potential 0) {l,j,i}) (QuarticSliceCoefficients.potential 0) :=
  explicit_constraint (mask side) (read side) (QuarticSliceCoefficients.potential 0) (canonical_degree 0)
    ij il jl (triple side i j l) (triple_high i j l) (triple_read i j l)

theorem fixed_entries (p : Potential side) (guarded : Constrained p)
    (i j l : DataIndex side) (not_real : ¬ IsReal i) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (g_ij : dataGroup i ≠ dataGroup j) (g_il : dataGroup i ≠ dataGroup l) (g_jl : dataGroup j ≠ dataGroup l) :
    p (({l,j,i} : Finset (DataIndex side)).map (index side).toEmbedding) =
      fixedCubic side {l,j,i} ∧
    ∀ q, q ≠ i → q ≠ j → q ≠ l →
      p (({l,j,i,q} : Finset (DataIndex side)).map (index side).toEmbedding) =
        channelCoefficients 0 {l,j,i,q} := by
  let I := index side i
  let J := index side j
  let L := index side l
  let fixed := QuarticSliceCoefficients.potential (side := side) 0
  have different {x y : DataIndex side} (h : x ≠ y) : index side x ≠ index side y :=
    fun same => h ((index side).injective same)
  obtain ⟨h₃,h₄⟩ := forced_coefficients (mask side) (read side) (read_surjective side) p fixed
    (different ij) (different il) (different jl) (triple side I J L) (triple_read I J L)
    (row I J L) (fixed {L,J,I})
    (canonical I J L (different ij) (different il) (different jl)) (guarded i j l not_real g_ij g_il g_jl)
  have three : ({l,j,i} : Finset (DataIndex side)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm il,Ne.symm jl]),
      Finset.card_insert_of_notMem (by simp [Ne.symm ij]),Finset.card_singleton]
  constructor
  · rw [← cubic_read (0 : Slot side → Bit) _ three,← potential_read]
    simpa [Finset.map_insert,I,J,L,fixed] using h₃
  · intro q qi qj ql
    rw [← potential_read]
    simpa [Finset.map_insert,I,J,L,fixed] using h₄ (index side q) (different qi) (different qj) (different ql)

private theorem enumerate (T : Finset (DataIndex side)) (four : T.card = 4) (i : DataIndex side) (hi : i ∈ T) :
    ∃ l j q : DataIndex side, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ q ≠ i ∧ q ≠ j ∧ q ≠ l ∧ T = {l,j,i,q} := by
  classical
  let A := T.erase i
  have sizeA : A.card = 3 := by rw [Finset.card_erase_of_mem hi,four]
  obtain ⟨j,hj⟩ : A.Nonempty := Finset.card_pos.mp (by rw [sizeA]; decide)
  let B := A.erase j
  have sizeB : B.card = 2 := by rw [Finset.card_erase_of_mem hj,sizeA]
  obtain ⟨l,hl⟩ : B.Nonempty := Finset.card_pos.mp (by rw [sizeB]; decide)
  let C := B.erase l
  have sizeC : C.card = 1 := by rw [Finset.card_erase_of_mem hl,sizeB]
  obtain ⟨q,hq⟩ : C.Nonempty := Finset.card_pos.mp (by rw [sizeC]; decide)
  obtain ⟨ji,jT⟩ := Finset.mem_erase.mp hj
  obtain ⟨lj,lA⟩ := Finset.mem_erase.mp hl
  obtain ⟨li,lT⟩ := Finset.mem_erase.mp lA
  obtain ⟨ql,qB⟩ := Finset.mem_erase.mp hq
  obtain ⟨qj,qA⟩ := Finset.mem_erase.mp qB
  obtain ⟨qi,qT⟩ := Finset.mem_erase.mp qA
  refine ⟨l,j,q,Ne.symm ji,Ne.symm li,Ne.symm lj,qi,qj,ql,?_⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro x belong
    simp only [Finset.mem_insert,Finset.mem_singleton] at belong
    rcases belong with rfl | rfl | rfl | rfl
    exacts [lT,jT,hi,qT]
  · rw [four,Finset.card_insert_of_notMem (by simp [lj,li,Ne.symm ql]),
      Finset.card_insert_of_notMem (by simp [ji,Ne.symm qj]),
      Finset.card_insert_of_notMem (by simp [Ne.symm qi]),Finset.card_singleton]

theorem quartic_entries (p : Potential side) (guarded : Constrained p)
    (group_ok : ∀ T : Finset (Fin (dataWidth side)),
        p T ≠ 0 → Set.InjOn (group side) (T : Set (Fin (dataWidth side)))) :
    QuarticEntries p (weightOf p) := by
  apply entries p group_ok
  intro T four unique includes_nonreal
  push Not at includes_nonreal
  obtain ⟨i,inside,special⟩ := includes_nonreal
  obtain ⟨l,j,q,ij,il,jl,qi,qj,ql,rfl⟩ := enumerate T four i inside
  have min_i : i ∈ ({l,j,i,q} : Finset (DataIndex side)) := by simp
  have min_j : j ∈ ({l,j,i,q} : Finset (DataIndex side)) := by simp
  have min_l : l ∈ ({l,j,i,q} : Finset (DataIndex side)) := by simp
  exact (fixed_entries p guarded i j l special ij il jl (fun h => ij (unique min_i min_j h))
    (fun h => il (unique min_i min_l h)) (fun h => jl (unique min_j min_l h))).2 q qi qj ql

end RSGPaper.QuarticFixedRows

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
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticCayleySupport

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses
open QuarticCayley

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {c : ℕ}
variable (classify : V → Option (Fin c)) (simple : classify 0 = none)

local notation "G" => baseGraph (palette classify simple)

def translationAut (a : V) : GraphAut G :=
  ⟨translation a, colored_base (palette classify simple) (translation_preserves classify simple a)⟩

theorem translation_read (a x : V) : (translationAut classify simple a).val x = a+x := rfl

theorem square (a : V) : translationAut classify simple a * translationAut classify simple a = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact QuarticCayley.cancel_twice a x

theorem edge_from_zero {u v : V} (edge : SimpleGraph.Adj G u v) : SimpleGraph.Adj G 0 (u+v) := by
  obtain ⟨i,h⟩ := edge
  refine ⟨i,?_⟩
  change classify (0+(u+v)) = some i
  rwa [zero_add]

theorem root_edge_valid {a : V} (edge : SimpleGraph.Adj G 0 a) :
    ValidAt G (.inr ⟨s(0,a),edge⟩) (translationAut classify simple a) := by
  apply valid_swap G edge _ (square classify simple a)
  · exact add_zero a
  · exact double a

variable (H : Subgroup (Equiv.Perm V)) (translated : ∀ a : V, translation a ∈ H)

include translated in
theorem root_edge_center {a : V} (edge : SimpleGraph.Adj G 0 a)
    (pointwise : ∀ g : GraphAut G, g.val ∈ H → g.val 0 = 0 → g.val a = a →
      translationAut classify simple a*g = g*translationAut classify simple a)
    (g : GraphAut G) (member : g.val ∈ H) (fixed : edgeImage G g ⟨s(0,a),edge⟩ = ⟨s(0,a),edge⟩) :
    translationAut classify simple a*g = g*translationAut classify simple a := by
  let t := translationAut classify simple a
  rcases setwise G edge g fixed with ⟨zero,atA⟩ | ⟨zero,atA⟩
  · exact pointwise g member zero atA
  · have inside : (t*g).val ∈ H := H.mul_mem (translated a) member
    have x : (t*g).val 0 = 0 := by
      change t.val (g.val 0) = 0
      rw [zero,translation_read,double]
    have y : (t*g).val a = a := by
      change t.val (g.val a) = a
      rw [atA,translation_read,add_zero]
    have comm := pointwise (t*g) inside x y
    apply mul_left_cancel (a := t)
    simpa only [mul_assoc] using comm

include translated in
theorem system [Finite V] (automorphisms : H ≤ GraphAut G) (σ : GraphAut G) (member : σ.val ∈ H)
    (valid : ValidAt G (.inl 0) σ)
    (rootCenter : ∀ g : GraphAut G, g.val ∈ H → g.val 0 = 0 → σ*g = g*σ)
    (edgeCenter : ∀ a : V, SimpleGraph.Adj G 0 a → ∀ g : GraphAut G, g.val ∈ H → g.val 0 = 0 → g.val a = a →
      translationAut classify simple a*g = g*translationAut classify simple a) :
    ∃ system : IdxType G .full → GraphAut G, IsSystem G .full system ∧
      ∀ i, (system i).val ∈ H := by
  have criterion : CentralWitnessCriterion G .full H := by
    intro a
    rcases a with u | e
    · let before := translationAut classify simple u
      have img : actK G .full before (.inl u) = .inl 0 := by
        exact congrArg Sum.inl (double u)
      refine ⟨before,translated u,?_⟩
      rw [img]
      exact ⟨σ,member,valid,fun g mem fixed => rootCenter g mem (Sum.inl.inj fixed)⟩
    · obtain ⟨⟨u,v⟩,edge⟩ := e
      let before := translationAut classify simple u
      let w := u+v
      have rootEdge := edge_from_zero classify simple edge
      let e' : SimpleGraph.edgeSet G := ⟨s(0,w),rootEdge⟩
      have repr : edgeImage G before ⟨s(u,v),edge⟩ = e' := by
        apply Subtype.ext
        change s(u+u,u+v) = s(0,w)
        rw [double]
      have img : actK G .full before (.inr ⟨s(u,v),edge⟩) = .inr e' := congrArg Sum.inr repr
      refine ⟨before,translated u,?_⟩
      rw [img]
      refine ⟨translationAut classify simple w,translated w,root_edge_valid classify simple rootEdge,?_⟩
      intro g inH fixed
      exact root_edge_center classify simple H translated rootEdge (edgeCenter w rootEdge) g inH
        (Sum.inr.inj fixed)
  obtain ⟨systems,works,supports⟩ := ((thm_3_2_supporting_subgroup_criterion G .full).1 H automorphisms).mpr criterion
  exact ⟨systems,works,supports.1⟩

end RSGPaper.QuarticCayleySupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticWitnessProfiles

open RSGRecognition

variable {V : Type} (G : SimpleGraph V) (ch : BinaryChart V)

theorem group_automorphisms (σ : IdxType G .full → GraphAut G) : witnessGroup G .full σ ≤ GraphAut G := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact (σ i).property

end RSGPaper.QuarticWitnessProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticRootWitness

open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticProfileKernel
open QuarticGenerators
open QuarticStepUniqueness
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses

variable {d r : Channel → ℕ}

theorem step_moves (R : Rules d r) (f : Profiles d r) (s : Step d) (x : Vertex d r)
    (fits : Matches R x s) (moves : ∃ i, f i (position R s i) ≠ 0) : pureAut f x ≠ x := by
  obtain ⟨i,changed⟩ := moves
  intro fixed
  have same := congrArg (fun y : Vertex d r => y.2 i) fixed
  change x.2 i + f i (x.1 i) = x.2 i at same
  have zero : f i (x.1 i) = 0 := add_left_cancel (same.trans (add_zero _).symm)
  exact changed ((congrFun fits.2.1 i).symm ▸ zero)

/-- A color-preserving pure profile fixing zero is a vertex witness if it moves every allowed step. -/
theorem root_valid (R : Rules d r) (f : Profiles d r) (member : f ∈ kernel R)
    (origin : ∀ i, f i 0 = 0) (moves : ∀ s, Valid R s → ∃ i, f i (position R s i) ≠ 0) :
    ∃ h : GraphAut (baseGraph (palette R)), h.val = pureAut f ∧ h.val ∈ colored (palette R) ∧
      ValidAt (baseGraph (palette R)) (.inl 0) h := by
  let G := baseGraph (palette R)
  have preserves := (mem_kernel_iff R f).mp member
  let h : GraphAut G := ⟨pureAut f,colored_base (palette R) preserves⟩
  have square : h*h = 1 := by
    apply Subtype.ext
    change pureAut f * pureAut f = 1
    rw [← pure_add,QuarticCayley.double,pure_zero]
  have fixed : h.val 0 = 0 := by
    apply Prod.ext
    · rfl
    · funext i
      change 0+f i 0 = 0
      rw [origin,add_zero]
  have active (x : Vertex d r) (adjacent : G.Adj 0 x) : h.val x ≠ x := by
    obtain ⟨i,interpreted⟩ := adjacent
    change classify R (0+x) = some i at interpreted
    rw [zero_add] at interpreted
    have present : rawColor R x ≠ none := by
      intro missing
      simp [classify,missing] at interpreted
    obtain ⟨s,fits⟩ := (raw_exists R x).mp present
    exact step_moves R f s x fits (moves s fits.1)
  have differs : h ≠ 1 := by
    let x : Vertex d r := (binaryGeometry false,0)
    have fit : Matches R x (.binary false) := ⟨trivial,rfl,fun _ _ => rfl⟩
    intro identical
    have equal := congrArg (fun e : GraphAut G => e.val x) identical
    exact step_moves R f (.binary false) x fit (moves _ trivial) equal
  exact ⟨h,rfl,preserves,square,differs,fixed,active⟩

open QuarticPrimaryLayout
open QuarticFirstPolar
open QuarticMask

variable {D R T M : Channel → ℕ}

theorem first_and_extra_move
    (layout : (j : Channel) → Layout (D j) (R j) (T j) (M j))
    (clauses : Set ((j : Channel) → Pos (D j)))
    (clauseHigh : ∀ a ∈ clauses, ∀ j, high (layout j) (a j) = 1)
    (guards : (j : Channel) → Bool → Pos (D j) → List ((Lab (R j) →ₗ[Bit] Bit) × Bit))
    (mask : (j : Channel) → Fin (M j) → Bool) (f : Profiles D R)
    (first : ∀ j copy p, q₁ (T j) (M j) ((layout j).label (f (primary j copy) p)) =
      profile (project (mask j)) ((layout j).position p))
    (extra : ∀ b : Bool, f (.inr b) 1 ≠ 0)
    (clauses_active : ∀ a ∈ clauses, ∃ j, profile (project (mask j)) ((layout j).position (a j)) ≠ 0) :
    let C := rules layout clauses clauseHigh guards
    ∀ s, Valid C s → ∃ i, f i (position C s i) ≠ 0 := by
  let C := rules layout clauses clauseHigh guards
  have lifts (j : Channel) (copy : Bool) (p : Pos (D j))
      (moves : profile (project (mask j)) ((layout j).position p) ≠ 0) : f (primary j copy) p ≠ 0 := by
    intro fixed
    have eq := first j copy p
    rw [fixed,map_zero,map_zero] at eq
    exact moves eq.symm
  change ∀ s : Step D, Valid C s → ∃ i, f i (position C s i) ≠ 0
  intro s valid
  cases s with
  | primary j copy a =>
      have here : (layout j).position a ∈ QuarticDirectionSpan.geometry := valid
      have nonzero : profile (project (mask j)) ((layout j).position a) ≠ 0 := by
        intro zero
        have h := geometry_with_mask (mask j) ((layout j).position a) here
        rw [zero] at h
        simp [pairing,CubicGauge.dot] at h
      exact ⟨primary j copy,by
        change f (primary j copy) (primaryGeometry j copy a (primary j copy)) ≠ 0
        rw [primary_at]
        exact lifts j copy a nonzero⟩
  | binary b => exact ⟨.inr b,by
      change f (.inr b) (binaryGeometry (d := D) b (.inr b)) ≠ 0
      rw [binary_at]
      exact extra b⟩
  | clause a =>
      obtain ⟨j,active⟩ := clauses_active a valid
      exact ⟨primary j false,lifts j false (a j) active⟩
  | comparison j a => exact ⟨marker,by
      change f marker (comparison j a marker) ≠ 0
      rw [compares_marker]
      exact extra false⟩
  | guard j copy a => exact ⟨marker,by
      change f marker (QuarticGraphSteps.guard C.high j copy a marker) ≠ 0
      rw [guards_marker]
      exact extra false⟩

end RSGPaper.QuarticRootWitness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1920000

noncomputable section

namespace RSGPaper.QuarticCanonicalWitness

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticStepUniqueness (guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem canonical_kernel (clauses : List (Clause side)) (w : Channel → Slot side → Bit) :
    systemProfile w ∈ kernel (QuarticGuardTable.rules clauses) := by
  let R := QuarticGuardTable.rules clauses
  intro s ok p ℓ listed
  cases s with
  | primary j copy a => exact False.elim (List.not_mem_nil listed)
  | binary b => exact False.elim (List.not_mem_nil listed)
  | clause c => exact False.elim (List.not_mem_nil listed)
  | comparison j a =>
    obtain ⟨L,L_rows,rfl⟩ := List.mem_map.mp listed
    have first : position R (.comparison j a) (primary j false) = a := by
      simp [position,comparison,Pi.add_apply,primary_away]
    have second : position R (.comparison j a) (primary j true) = a := by
      simp [position,comparison,Pi.add_apply,primary_away]
    have read (copy : Bool) (step : position R (.comparison j a) (primary j copy) = a) :
        labelDifference p (p+position R (.comparison j a)) (systemProfile w) (primary j copy) =
          delta a (primaryProfile (w j)) (p (primary j copy)) := by
      change primaryProfile (w j) (p (primary j copy))+
        primaryProfile (w j) (p (primary j copy)+position R (.comparison j a) (primary j copy)) = _
      rw [step]
      rfl
    change L (labelDifference p (p+position R (.comparison j a)) (systemProfile w) (primary j false)+
      labelDifference p (p+position R (.comparison j a)) (systemProfile w) (primary j true)) = 0
    rw [read false first,read true second,map_add,
      QuarticCanonicalComparison.same_row (w j) a _ _ L L_rows,QuarticCayley.double]
  | guard j copy a =>
    obtain ⟨L,L_rows,rfl⟩ := List.mem_map.mp listed
    have step : position R (.guard j copy a) (primary j copy) = a := by
      simp [R,position,QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply]
    have read : labelDifference p (p+position R (.guard j copy a)) (systemProfile w) (primary j copy) =
        delta a (primaryProfile (w j)) (p (primary j copy)) := by
      change primaryProfile (w j) (p (primary j copy))+
        primaryProfile (w j) (p (primary j copy)+position R (.guard j copy a) (primary j copy)) = _
      rw [step]
      rfl
    have mark : labelDifference p (p+position R (.guard j copy a)) (systemProfile w) marker = 1 := by
      change p marker+(p marker+QuarticGraphSteps.guard R.high j copy a marker) = 1
      rw [guards_marker,QuarticCayley.cancel_twice]
    change L.1 (labelDifference p (p+position R (.guard j copy a)) (systemProfile w) (primary j copy)) +
      L.2 * labelDifference p (p+position R (.guard j copy a)) (systemProfile w) marker (0 : Fin 1) = 0
    rw [read,mark]
    have correct := QuarticCanonicalGuards.raw_equation clauses j copy (w j) a (p (primary j copy)) L L_rows
    rw [correct]
    simp only [Pi.one_apply,mul_one,QuarticCayley.double]

theorem moves (clauses : List (Clause side)) (active : NonemptyClauses clauses) (w : Channel → Slot side → Bit) :
    ∀ s, Valid (QuarticGuardTable.rules clauses) s →
      ∃ i, systemProfile w i (position (QuarticGuardTable.rules clauses) s i) ≠ 0 := by
  apply QuarticRootWitness.first_and_extra_move (fun _ => layout side) (clauseSet clauses) (clause_high clauses)
    (guardRows clauses) (fun _ => keepFirst side)
  · intro j copy p
    change QuarticPrimaryLayout.q₁ (dataWidth side) (firstWidth side)
      ((layout side).label ((layout side).label.symm (native (w j) ((layout side).position p)))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · intro b
    change (1 : Pos 1) ≠ 0
    decide
  · rintro _ ⟨c,present,rfl⟩
    obtain ⟨j,slot,sign,at_j⟩ := active c present
    refine ⟨j,?_⟩
    unfold clauseDirections
    rw [LinearEquiv.apply_symm_apply,at_j]
    exact active_moves slot sign

theorem vertex_witness (clauses : List (Clause side)) (active : NonemptyClauses clauses)
    (w : Channel → Slot side → Bit) :
    let R := QuarticGuardTable.rules clauses
    ∃ g : GraphAut (baseGraph (palette R)), g.val = pureAut (systemProfile w) ∧ g.val ∈ colored (palette R) ∧
      ValidAt (baseGraph (palette R)) (.inl 0) g :=
  QuarticRootWitness.root_valid _ (systemProfile w) (canonical_kernel clauses w) (system_origin w)
    (moves clauses active w)

end RSGPaper.QuarticCanonicalWitness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1790000

noncomputable section

namespace RSGPaper.QuarticGroupLifts

open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticProfileKernel
open QuarticColoredChart
open QuarticProductChart
open QuarticLabelAction
open QuarticPaletteGeometry
open QuarticWitnessKernel
open QuarticDerivatives
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

local notation "actF" => QuarticWitnessKernel.act

theorem action_in_factors (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (inside : g ∈ colored (palette R))
    (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤) (nonempty : ∀ j, (R.geometry j).Nonempty)
    (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤) :
    ∃ a f, g = actF a f := by
  obtain ⟨a,f,native⟩ := action_shape R g inside spans nonempty rows_span
  refine ⟨a,f,?_⟩
  apply Equiv.ext
  intro x
  rw [act_apply a f x]
  have reads (i : Factor) : ((g x).1 i,(g x).2 i) = (x.1 i+a i,x.2 i+f i (x.1 i)) := by
    have seen := native (assemble.symm x) i
    rw [coordinateAction,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply] at seen
    exact seen
  exact Prod.ext (funext fun i => congrArg Prod.fst (reads i)) (funext fun i => congrArg Prod.snd (reads i))

theorem group_colored (R : Rules d r) (σ : IdxType (baseGraph (palette R)) .full → GraphAut (baseGraph (palette R)))
    (witnesses : ∀ i, (σ i).val ∈ colored (palette R)) :
    witnessGroup (baseGraph (palette R)) .full σ ≤ colored (palette R) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact witnesses i

theorem lift (R : Rules d r) (connected : (baseGraph (palette R)).Connected)
    (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤) (nonempty : ∀ j, (R.geometry j).Nonempty)
    (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤)
    (σ : IdxType (baseGraph (palette R)) .full → GraphAut (baseGraph (palette R)))
    (system : IsSystem (baseGraph (palette R)) .full σ)
    (witnesses : ∀ i, (σ i).val ∈ colored (palette R)) (a : Positions d) :
    ∃ f : Profiles d r, actF a f ∈ witnessGroup (baseGraph (palette R)) .full σ := by
  let G := baseGraph (palette R)
  let H := witnessGroup G .full σ
  have condition := thm_3_2_supporting_subgroup_criterion G .full
  obtain ⟨g,inside,moves⟩ := condition.2.2 (by decide) connected H σ system (condition.2.1 σ system) 0 (a,0)
  obtain ⟨b,f,shape⟩ := action_in_factors R g (group_colored R σ witnesses inside) spans nonempty rows_span
  have direction := congrArg Prod.fst moves
  change (g (0 : Vertex d r)).1 = a at direction
  rw [shape,act_apply,show (0 : Vertex d r).1 = 0 from rfl,zero_add] at direction
  change b = a at direction
  refine ⟨f,?_⟩
  rwa [shape,direction] at inside

theorem act_zero (f : Profiles d r) : actF (0 : Positions d) f = pureAut f := by
  simp [QuarticWitnessKernel.act,QuarticGenerators.position_zero]

theorem shifted_zero (f : Profiles d r) : shifted (0 : Positions d) f = f := by
  funext i x
  change f i (x+0) = _
  rw [add_zero]

theorem shifted_add (a : Positions d) (f g : Profiles d r) :
    shifted a (f+g) = shifted a f+shifted a g := by
  funext i
  exact map_add (QuarticWitnessKernel.translate (a i)) (f i) (g i)

theorem conjugation (a : Positions d) (q f : Profiles d r) :
    actF a q * pureAut f * (actF a q)⁻¹ = pureAut (shifted a f) := by
  rw [act_inv_apply,← act_zero f,act_mul,add_zero,shifted_zero,act_mul,QuarticCayley.double,
    shifted_add,act_zero]
  have cancel : shifted a q + (shifted a f+shifted a q) = shifted a f := by
    rw [add_comm (shifted a f) (shifted a q),QuarticCayley.cancel_twice]
  rw [cancel]

def differentiate (a : Positions d) (f : Profiles d r) : Profiles d r := fun i => delta (a i) (f i)

theorem only_factor (H : Subgroup (Equiv.Perm (Vertex d r))) (a : Positions d) (q f : Profiles d r)
    (shift : actF a q ∈ H) (pure : pureAut f ∈ H) :
    pureAut (differentiate a f) ∈ H := by
  have translated : pureAut (shifted a f) ∈ H := by
    rw [← conjugation a q f]
    exact H.mul_mem (H.mul_mem shift pure) (H.inv_mem shift)
  have combined := H.mul_mem translated pure
  rw [← QuarticGenerators.pure_add] at combined
  have repr : shifted a f+f = differentiate a f := by
    funext i
    change QuarticWitnessKernel.translate (a i) (f i)+f i = delta (a i) (f i)
    rw [read_translate,add_comm (f i) (delta (a i) (f i)),add_assoc,QuarticCayley.double,add_zero]
  rwa [repr] at combined

theorem derivative_single (f : Profiles d r) (i : Factor) (a : Pos (width d i)) :
    differentiate (Pi.single i a) f = Pi.single i (delta a (f i)) := by
  funext j
  by_cases equal : j = i
  · subst j
    simp [differentiate]
  · rw [differentiate,Pi.single_eq_of_ne equal,Pi.single_eq_of_ne equal,delta_zero_direction]

end RSGPaper.QuarticGroupLifts

end

section

set_option autoImplicit false
set_option maxHeartbeats 1770000

namespace RSGPaper.QuarticLocalWitnessSpace

open QuarticGraphSteps
open QuarticRootAction
open QuarticProfileKernel
open QuarticGroupLifts
open QuarticWitnessKernel

variable {d r : Channel → ℕ}

def pureSpace (H : Subgroup (Equiv.Perm (Vertex d r))) : Submodule Bit (Profiles d r) where
  carrier := {f | pureAut f ∈ H}
  zero_mem' := by
    change pureAut (0 : Profiles d r) ∈ H
    rw [QuarticGenerators.pure_zero]
    exact H.one_mem
  add_mem' := by
    intro f g first second
    change pureAut (f+g) ∈ H
    rw [QuarticGenerators.pure_add]
    exact H.mul_mem first second
  smul_mem' := by
    intro s f has
    have bit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    change pureAut (s•f) ∈ H
    rcases bit s with rfl | rfl
    · rw [zero_smul,QuarticGenerators.pure_zero]
      exact H.one_mem
    · rwa [one_smul]

def localSpace (H : Subgroup (Equiv.Perm (Vertex d r))) (i : Factor) :
    Submodule Bit (Profile (width d i) (width r i)) :=
  (pureSpace H).comap (LinearMap.single Bit (fun j => Profile (width d j) (width r j)) i)

theorem local_mem (H : Subgroup (Equiv.Perm (Vertex d r))) (i : Factor)
    (f : Profile (width d i) (width r i)) :
    f ∈ localSpace H i ↔ pureAut (Pi.single i f) ∈ H := Iff.rfl

def LiftsAll (H : Subgroup (Equiv.Perm (Vertex d r))) : Prop :=
  ∀ a : Positions d, ∃ q : Profiles d r, QuarticWitnessKernel.act a q ∈ H

theorem global_delta (H : Subgroup (Equiv.Perm (Vertex d r))) (lifts : LiftsAll H)
    (f : Profiles d r) (supported : pureAut f ∈ H) (i : Factor) (a : Pos (width d i)) :
    delta a (f i) ∈ localSpace H i := by
  obtain ⟨q,lifted⟩ := lifts (Pi.single i a)
  have taken := only_factor H (Pi.single i a) q f lifted supported
  rw [derivative_single] at taken
  exact (local_mem H i _).mpr taken

theorem closed_delta (H : Subgroup (Equiv.Perm (Vertex d r))) (lifts : LiftsAll H)
    (i : Factor) (f : Profile (width d i) (width r i)) (inside : f ∈ localSpace H i) (a : Pos (width d i)) :
    delta a f ∈ localSpace H i := by
  have h := global_delta H lifts (Pi.single i f) ((local_mem H i f).mp inside) i a
  rwa [Pi.single_eq_same] at h

theorem local_translate (H : Subgroup (Equiv.Perm (Vertex d r))) (lifts : LiftsAll H)
    (i : Factor) (f : Profile (width d i) (width r i)) (inside : f ∈ localSpace H i)
    (a : Pos (width d i)) : QuarticWitnessKernel.translate a f ∈ localSpace H i := by
  obtain ⟨q,lifted⟩ := lifts (Pi.single i a)
  have h : pureAut (shifted (Pi.single i a) (Pi.single i f)) ∈ H := by
    rw [← conjugation (Pi.single i a) q (Pi.single i f)]
    exact H.mul_mem (H.mul_mem lifted ((local_mem H i f).mp inside)) (H.inv_mem lifted)
  have shape : shifted (Pi.single i a) (Pi.single i f) = Pi.single i (QuarticWitnessKernel.translate a f) := by
    funext j
    by_cases eq : j = i
    · subst j
      simp [shifted]
    · rw [shifted,Pi.single_eq_of_ne eq,Pi.single_eq_of_ne eq,Pi.single_eq_of_ne eq,map_zero]
  rw [shape] at h
  exact (local_mem H i _).mpr h

theorem centered_delta_mem (H : Subgroup (Equiv.Perm (Vertex d r))) (lifts : LiftsAll H)
    (f : Profiles d r) (supported : pureAut f ∈ H) (i : Factor) (c a : Pos (width d i)) :
    delta a (QuarticNormalizeProfile.centered (f i) c) ∈ localSpace H i := by
  have h : delta a (QuarticNormalizeProfile.centered (f i) c) = QuarticWitnessKernel.translate c (delta a (f i)) :=
    funext (QuarticNormalizeProfile.centered_delta (f i) a c)
  rw [h]
  exact local_translate H lifts i _ (global_delta H lifts f supported i a) c

theorem center_adjustment (H : Subgroup (Equiv.Perm (Vertex d r))) (lifts : LiftsAll H)
    (f : Profiles d r) (supported : pureAut f ∈ H) (i : Factor) (c : Pos (width d i))
    (constant : (fun _ => f i c) ∈ localSpace H i) :
    QuarticNormalizeProfile.centered (f i) c + f i ∈ localSpace H i := by
  have equal : QuarticNormalizeProfile.centered (f i) c+f i = delta c (f i) + (fun _ => f i c) := by
    funext x
    change (f i (x+c)+f i c)+f i x = (f i x+f i (x+c))+f i c
    abel
  rw [equal]
  exact (localSpace H i).add_mem (global_delta H lifts f supported i c) constant

theorem replaces (H : Subgroup (Equiv.Perm (Vertex d r))) (f after : Profiles d r)
    (inside : pureAut f ∈ H) (additions : ∀ i, after i+f i ∈ localSpace H i) :
    pureAut after ∈ H := by
  classical
  have all : after+f ∈ pureSpace H := by
    have decomposition : after+f = ∑ i : Factor, Pi.single i (after i+f i) := by
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
        rfl
      · intro i _ ne
        exact Pi.single_eq_of_ne (Ne.symm ne) _
      · simp
    rw [decomposition]
    apply Submodule.sum_mem
    intro i _
    exact (local_mem H i _).mp (additions i)
  have both := (pureSpace H).add_mem all inside
  change (after+f)+f ∈ pureSpace H at both
  rw [add_assoc,QuarticCayley.double,add_zero] at both
  exact both

end RSGPaper.QuarticLocalWitnessSpace

end

section

set_option autoImplicit false
set_option maxHeartbeats 1540000

noncomputable section

namespace RSGPaper.QuarticNativeWitnessSpace

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGraphSteps (Channel Factor Vertex primary)
open QuarticRootAction
open QuarticProfileKernel
open QuarticLocalWitnessSpace

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def encoding (side : ℕ) : (Position side → Label side) →ₗ[Bit] Profile (posWidth side) (labWidth side) where
  toFun := encode
  map_add' f g := by
    funext x
    exact map_add (layout side).label.symm _ _
  map_smul' a f := by
    funext x
    exact map_smul (layout side).label.symm a _

theorem encode_delta (a : Position side) (f : Position side → Label side) :
    encode (Δ a f) = delta ((layout side).position.symm a) (encode f) := by
  have h := decode_delta ((layout side).position.symm a) (encode f)
  rw [decode_encode,LinearEquiv.apply_symm_apply] at h
  have equal := congrArg encode h
  rw [encode_decode] at equal
  exact equal.symm

theorem encode_center (f : Profile (posWidth side) (labWidth side)) (a : Position side) :
    encode (QuarticNormalizeProfile.centered (decode f) a) =
      QuarticNormalizeProfile.centered f ((layout side).position.symm a) := by
  funext x
  simp [encode,decode,QuarticNormalizeProfile.centered,map_add]

def nativeSpace (H : Subgroup (Equiv.Perm (Vertex (fun _ => posWidth side) (fun _ => labWidth side))))
    (j : Channel) (copy : Bool) : Submodule Bit (Position side → Label side) :=
  (localSpace H (primary j copy)).comap (encoding side)

theorem native_closed (H : Subgroup (Equiv.Perm (Vertex (fun _ => posWidth side) (fun _ => labWidth side))))
    (lifts : LiftsAll H) (j : Channel) (copy : Bool) (f : Position side → Label side)
    (inside : f ∈ nativeSpace H j copy) (a : Position side) :
    Δ a f ∈ nativeSpace H j copy := by
  change encode (Δ a f) ∈ localSpace H (primary j copy)
  rw [encode_delta]
  exact closed_delta H lifts _ _ inside _

theorem native_centered_derivative (H : Subgroup (Equiv.Perm (Vertex (fun _ => posWidth side) (fun _ => labWidth side))))
    (lifts : LiftsAll H) (f : Profiles (fun _ => posWidth side) (fun _ => labWidth side))
    (mem : pureAut f ∈ H) (j : Channel) (copy : Bool) (c a : Position side) :
    Δ a (QuarticNormalizeProfile.centered (decode (f (primary j copy))) c) ∈ nativeSpace H j copy := by
  change encode (Δ a (QuarticNormalizeProfile.centered (decode (f (primary j copy))) c)) ∈
    localSpace H (primary j copy)
  rw [encode_delta,encode_center]
  exact centered_delta_mem H lifts f mem _ _ _

end RSGPaper.QuarticNativeWitnessSpace

end

section

set_option autoImplicit false
set_option maxHeartbeats 1520000

namespace RSGPaper.QuarticResidualProfile

open QuarticGraphSteps (Bit)
open QuarticWitnessKernel
open QuarticDerivatives

variable {n m : ℕ} {V W : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]

theorem data_constant (D : Lab m →ₗ[Bit] V) (Q : Lab m →ₗ[Bit] W) (f : Profile n m)
    (inside : f ∈ space D Q) (a x : Pos n) : D (delta a f x) = D (delta a f 0) := by
  have h : conditions D Q f := inside
  have at_zero := h.1 x a 0
  change D (delta a f 0+delta a f (0+x)) = 0 at at_zero
  rw [zero_add,map_add,add_comm] at at_zero
  exact add_right_cancel (at_zero.trans (QuarticCayley.double _).symm)

end RSGPaper.QuarticResidualProfile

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

def jField (x : Position side) : E (dataWidth side) := (projection (dataWidth side) x).1

def readField (y : E (dataWidth side)) : Data side :=
  fun i => (coordinates (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)).symm y (i.castAdd (dataWidth side+3))

theorem field_read (x : Position side) : readField (jField x) = read side x := by
  funext i
  change ((coordinates (fieldWidth (dataWidth side)) _).symm
    (coordinates _ _ (blocks (dataWidth side) x.1).1)) (i.castAdd (dataWidth side+3)) = _
  rw [LinearEquiv.symm_apply_apply,blocks_first_read,read_at]
  rfl

theorem field_zero : readField (0 : E (dataWidth side)) = 0 := by
  funext i
  unfold readField
  rw [map_zero]
  rfl

theorem embedding_injective (data : ℕ) : Function.Injective (embedding data) := by
  intro x y h
  apply (outputFields data).symm.injective
  exact congrArg Prod.fst h

theorem second_polar_detects {a b : Position side} (zero : nativePolar (dataWidth side) a b = 0) :
    jField a = 0 ∨ jField b = 0 ∨ jField b = jField a := by
  let P := projection (dataWidth side)
  have pure := (embedding_injective (dataWidth side))
    (zero.trans (map_zero (embedding (dataWidth side))).symm)
  change QuarticSecondPolar.secondPolar (P a) (P b) = 0 at pure
  have z := congrArg (fun p : QuarticSecondPolar.Gradient (E (dataWidth side)) => p.2.1) pure
  change QuarticField.cubicPolar (jField a) (jField b) = 0 at z
  by_cases a_zero : jField a = 0
  · exact Or.inl a_zero
  · exact Or.inr ((QuarticField.cubicPolar_kernel a_zero).mp z)

theorem delta_zero_dir {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B] (f : A → B) (x : A) :
    QuarticJointGuards.delta 0 f x = 0 := by
  simp [QuarticJointGuards.delta,QuarticCayley.double]

theorem delta_square {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    (f : A → B) (a x : A) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta a f) x = 0 := by
  change QuarticJointGuards.delta a f (x+a) + QuarticJointGuards.delta a f x = 0
  rw [QuarticJointGuards.delta_period a f x,QuarticCayley.double]

theorem kills_data_at_second_polar (p : Coefficients (dataWidth side)) (a b x : Position side)
    (vanish : nativePolar (dataWidth side) b a = 0) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (QuarticCanonicalData.profile p)) x = 0 := by
  rw [data_double]
  rcases second_polar_detects vanish with bz | az | ab
  · have zero : read side b = 0 := (field_read b).symm.trans ((congrArg readField bz).trans field_zero)
    rw [zero]
    have h : QuarticJointGuards.delta 0 (gradient p) = 0 :=
      funext (delta_zero_dir (gradient p))
    rw [h]
    exact QuarticCayley.double (0 : Data side)
  · have zero : read side a = 0 := (field_read a).symm.trans ((congrArg readField az).trans field_zero)
    rw [zero,delta_zero_dir]
  · have same : read side a = read side b := (field_read a).symm.trans ((congrArg readField ab).trans (field_read b))
    rw [same,delta_square]

end RSGPaper.QuarticLocalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1880000

noncomputable section

namespace RSGPaper.QuarticCopySpan

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticDataTensor
open QuarticCoreCoordinates

variable {side : ℕ}

theorem field_larger (side : ℕ) (positive : 0 < side) :
    ∃ x : FieldAt side, x ≠ 0 ∧ x ≠ 1 := by
  classical
  let _ := Fintype.ofFinite (FieldAt side)
  by_contra h
  push Not at h
  have contain : (Finset.univ : Finset (FieldAt side)) ⊆ {0,1} := by
    intro x _
    have sides : x = 0 ∨ x = 1 := by
      by_cases at_zero : x = 0
      · exact Or.inl at_zero
      · exact Or.inr (h x at_zero)
    simpa using sides
  have sizes := Finset.card_le_card contain
  have size : Fintype.card (FieldAt side) = 2^(side+1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 (side+1) (Nat.succ_ne_zero side)
  rw [Finset.card_univ,size,Finset.card_insert_of_notMem (by simp),Finset.card_singleton] at sizes
  have big : 2^1 < 2^(side+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

end RSGPaper.QuarticCopySpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1880000

noncomputable section

namespace RSGPaper.QuarticNormalizationData

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticLocalProfiles
open QuarticCanonicalResidual
open QuarticNativeWitnessSpace
open QuarticProjectedData
open QuarticSecondCorrection
open QuarticDataTensor

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem double_shape (f : Position side → Label side) (p : Coefficients (dataWidth side))
    (L : Position side →ₗ[Bit] Position side) (shape : Shape f p L) (a b x : Position side) :
    Δ a (Δ b f) x =
      (Δ a (Δ b (QuarticCanonicalData.profile p)) x,QuarticFirstPolar.polar b a,nativePolar (dataWidth side) b a) := by
  have repr : f = fun x => (QuarticCanonicalData.profile p x,firstProfile side x,
      QuarticNativeSecond.profile (dataWidth side) x+L x) := funext shape
  rw [repr]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact first_double a b x
    · let g := fun x => QuarticNativeSecond.profile (dataWidth side) x+L x
      have constant := double_of_affine (Δ b g) (g b) (nativePolar (dataWidth side) b)
        (corrected_difference (dataWidth side) g L (fun _ => rfl) b) a x
      exact constant

end RSGPaper.QuarticNormalizationData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNormalizationFirst

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizationData
open QuarticNativeWitnessSpace
open QuarticNativeSecond
open QuarticSecondCorrection
open QuarticFirstGuardRows
open QuarticFirstCorrection
open QuarticLocalProfiles

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem second_polar_right_zero (a b : Position side)
    (zero : projection (dataWidth side) a = 0) : nativePolar (dataWidth side) b a = 0 := by
  unfold nativePolar
  simp only [LinearMap.comp_apply,zero,map_zero]

theorem second_polar_left_zero (a b : Position side)
    (zero : projection (dataWidth side) b = 0) : nativePolar (dataWidth side) b a = 0 := by
  unfold nativePolar
  simp only [LinearMap.comp_apply,zero]
  have z : QuarticSecondPolar.secondPolar 0 (projection (dataWidth side) a) = 0 := by
    rcases projection (dataWidth side) a with ⟨j,u,n⟩
    simp [QuarticSecondPolar.secondPolar]
  change embedding (dataWidth side) (QuarticSecondPolar.secondPolar 0 (projection (dataWidth side) a)) = 0
  rw [z,map_zero]

theorem first_constants (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (z : Position side) :
    ((0,z,0) : Label side) ∈ constants S := by
  have from_pair (a b z : Position side) (first : QuarticFirstPolar.polar b a = z)
      (second : nativePolar (dataWidth side) b a = 0) : ((0,z,0) : Label side) ∈ constants S := by
    change (fun _ => (0,z,0)) ∈ S
    have representation : Δ a (Δ b f) = fun _ => (0,z,0) := by
      funext x
      rw [double_shape f p L shape,kills_data_at_second_polar p a b x second,first,second]
    rw [← representation]
    exact closed _ (start b) a
  have not_w : projection (dataWidth side) (wAxis (firstWidth side)) = 0 := by
    change positionFields (dataWidth side) (0 : U side) = 0
    exact map_zero _
  have not_v (i : Fin (firstWidth side)) : projection (dataWidth side) (vAxis i) = 0 := by
    change positionFields (dataWidth side) (0 : U side) = 0
    exact map_zero _
  let insertFirst : Position side →ₗ[Bit] Label side := (LinearMap.inr Bit _ _).comp (LinearMap.inl Bit _ _)
  have units : unitDirections (firstWidth side) ⊆ (constants S).comap insertFirst := by
    intro u in_units
    rcases in_units with (⟨i,rfl⟩ | ⟨i,rfl⟩) | high
    · exact from_pair (vAxis i) (wAxis (firstWidth side)) (uAxis i) (polar_w (vAxis i))
        (second_polar_right_zero _ _ (not_v i))
    · exact from_pair (uAxis i) (wAxis (firstWidth side)) (vAxis i) (polar_w (uAxis i))
        (second_polar_left_zero _ _ not_w)
    · have equal : u = wAxis (firstWidth side) := Set.mem_singleton_iff.mp high
      subst u
      let i : Fin (firstWidth side) := ⟨0,by have positive := geometric_width side; omega⟩
      have report : QuarticFirstPolar.polar (uAxis i) (vAxis i) = wAxis (firstWidth side) := by
        rw [polar_u]
        simp [vAxis,wAxis,BooleanMonomials.indicator]
      exact from_pair (vAxis i) (uAxis i) (wAxis (firstWidth side)) report (second_polar_right_zero _ _ (not_v i))
  have top : (⊤ : Submodule Bit (Position side)) ≤ (constants S).comap insertFirst :=
    QuarticPrimaryLayout.unit_span (firstWidth side) ▸ Submodule.span_le.mpr units
  exact top Submodule.mem_top

end RSGPaper.QuarticNormalizationFirst

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

noncomputable section

namespace RSGPaper.QuarticFieldDualSpan

open QuarticSecondPolar

local notation "K" => ZMod 2

variable {F : Type} [Field F] [CharP F 2] [Algebra K F] {n : ℕ}

theorem dual_eval (basis : Module.Basis (Fin n) K F) (ℓ : Dual F →ₗ[K] K) :
    ∃ z : F, ∀ α : Dual F, ℓ α = α z := by
  let z := ∑ i, ℓ (basis.dualBasis i) • basis i
  refine ⟨z,fun α => ?_⟩
  have sum := congrArg ℓ (basis.dualBasis.sum_repr α)
  simp only [map_sum,map_smul,smul_eq_mul] at sum
  rw [← sum]
  unfold z
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.Basis.dualBasis_repr]
  exact mul_comm _ _

theorem forms_span (basis : Module.Basis (Fin n) K F) (larger : ∃ x : F, x ≠ 0 ∧ x ≠ 1) :
    Submodule.span K {s : Dual F | ∃ u : F, ∃ α : Dual F, s = α.comp (fieldPolar u)} = ⊤ := by
  let S := Submodule.span K {s : Dual F | ∃ u : F, ∃ α : Dual F, s = α.comp (fieldPolar u)}
  apply top_unique
  intro f _
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S f).mp
  intro ℓ member
  obtain ⟨z,reads⟩ := dual_eval basis ℓ
  have inKernel (x : F) : fieldPolar x z = 0 := by
    apply basis.repr.injective
    apply Finsupp.ext
    intro i
    have belong : (basis.dualBasis i).comp (fieldPolar x) ∈ S := Submodule.subset_span ⟨x,_,rfl⟩
    have zero := (Submodule.mem_dualAnnihilator (W := S) ℓ).mp member _ belong
    rw [reads] at zero
    change (basis.dualBasis i) (fieldPolar x z) = 0 at zero
    rw [Module.Basis.dualBasis_apply] at zero
    rw [map_zero,Finsupp.zero_apply]
    exact zero
  have one : z = 0 ∨ z = 1 :=
    (QuarticField.cubicPolar_kernel (one_ne_zero : (1 : F) ≠ 0)).mp (inKernel 1)
  obtain ⟨x,x_nonzero,not_one⟩ := larger
  have other : z = 0 ∨ z = x := (QuarticField.cubicPolar_kernel x_nonzero).mp (inKernel x)
  have zero : z = 0 := by
    rcases one with h|h
    · exact h
    · rcases other with h₀|hx
      · exact h₀
      · exact (not_one (hx.symm.trans h)).elim
  rw [reads,zero,map_zero]

end RSGPaper.QuarticFieldDualSpan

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

theorem centered_preserves (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (f : Position side → Label side) (holds : Holds clauses j copy f) (c : Position side) :
    Holds clauses j copy (QuarticNormalizeProfile.centered f c) := by
  intro a nonzero r listed x
  have h : Δ a (QuarticNormalizeProfile.centered f c) x = Δ a f (x+c) := by
    unfold QuarticJointGuards.delta QuarticNormalizeProfile.centered
    rw [add_assoc x a c,add_assoc x c a,add_comm a c]
    calc
      _ = f (x+(c+a))+f (x+c)+(f c+f c) := by abel
      _ = _ := by rw [QuarticCayley.double,add_zero]
  rw [h]
  exact holds a nonzero r listed (x+c)

theorem root_holds (clauses : List (Clause side))
    (g : Equiv.Perm (Vertex (fun _ => posWidth side) (fun _ => labWidth side)))
    (keeps : g ∈ ColorRemovalAction.colored (QuarticPalette.palette (rules clauses)))
    (f : Profiles (fun _ => posWidth side) (fun _ => labWidth side)) (pure : Pure g f)
    (origins : ∀ i, f i 0 = 0) (marked : f marker 1 (0 : Fin 1) = 1) (j : Channel) (copy : Bool) :
    Holds clauses j copy (decode (f (primary j copy))) := by
  intro dir nonzero n requested x
  let A := (layout side).position
  let rawDir := A.symm dir
  let rawX := A.symm x
  have is_nonzero : rawDir ≠ 0 := by
    intro opposite
    apply nonzero
    exact A.symm.injective (opposite.trans (map_zero A.symm).symm)
  have raw_row : package n ∈ (rules clauses).guardRows j copy rawDir := by
    apply (listed clauses j copy rawDir (package n)).mpr
    refine ⟨n,?_,rfl⟩
    change Request clauses j copy (A (A.symm dir)) n
    rw [LinearEquiv.apply_symm_apply]
    exact requested
  have h := QuarticRootAction.guard_equation (rules clauses) g keeps f pure origins marked
    j copy rawDir is_nonzero (package n).1 (package n).2 raw_row rawX
  have decoded := congrFun (decode_delta rawDir (f (primary j copy))) (A rawX)
  change decode (delta rawDir (f (primary j copy))) (A rawX) =
    Δ (A rawDir) (decode (f (primary j copy))) (A rawX) at decoded
  rw [read_decode,show A rawDir = dir from A.apply_symm_apply dir,
    show A rawX = x from A.apply_symm_apply x] at decoded
  rw [← decoded]
  change (package n).1 (f (primary j copy) rawX+f (primary j copy) (rawX+rawDir)) = (package n).2
  rw [add_comm (f (primary j copy) rawX)]
  exact h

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

def second (f : Position side → Label side) : Position side → Position side := fun x => (f x).2.2

private theorem e_nonzero {n : ℕ} (i : Fin n) : e i ≠ 0 := by
  intro h
  have same := congrFun h i
  simp [indicator] at same

theorem unit_nonzero (x : Position side) (unit : x ∈ unitDirections (firstWidth side)) : x ≠ 0 := by
  rcases unit with (⟨i,rfl⟩ | ⟨i,rfl⟩) | other
  · intro eq
    exact e_nonzero i (congrArg Prod.fst eq)
  · intro eq
    exact e_nonzero i (congrArg (fun a : Position side => a.2.1) eq)
  · have eq : x = wAxis (firstWidth side) := Set.mem_singleton_iff.mp other
    rw [eq]
    intro zero
    exact (by decide : (1 : Bit) ≠ 0) (congrArg (fun a : Position side => a.2.2) zero)

theorem second_offsets (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (f : Position side → Label side) (holds : Holds clauses j copy f)
    (origin : f 0 = 0) :
    ∃ L : Position side →ₗ[Bit] Position side, ∀ x,
      second f x = QuarticNativeSecond.profile (dataWidth side) x + L x := by
  have offsets (a x : Position side) :
      QuarticGaugeCoordinates.scalarNative a (second f) x =
        QuarticGaugeCoordinates.scalarNative a (QuarticNativeSecond.profile (dataWidth side)) 0 := by
    change pairing a (Δ a (second f) x) =
      pairing a (Δ a (QuarticNativeSecond.profile (dataWidth side)) 0)
    rw [QuarticJointGuards.delta_zero a _ (QuarticSecondCorrection.native_origin (dataWidth side))]
    by_cases zero : a = 0
    · subst a
      simp [pairing,CubicGauge.dot]
    · exact holds a zero _ (.secondScalar a) x
  obtain ⟨L,_,shape⟩ := QuarticSecondCorrection.correction (dataWidth side) (second f)
    (congrArg (fun y : Label side => y.2.2) origin) offsets
  exact ⟨L,shape⟩

end RSGPaper.QuarticNormalizeGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1660000

noncomputable section

namespace RSGPaper.QuarticSecondSupport

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNativeSecond
open QuarticGuardTable
open QuarticGuardLaws
open QuarticNormalizeGuards
open QuarticGraphSteps (Channel)

variable {side : ℕ}

def finalBlock (side : ℕ) : QuarticSecondPolar.Gradient (E (dataWidth side)) →ₗ[Bit] E (dataWidth side) :=
  (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)

def allowed (side : ℕ) : Submodule Bit (Position side) :=
  (finalBlock side).ker.map (embedding (dataWidth side))

theorem member_iff (x : Position side) :
    x ∈ allowed side ↔ ∃ y : QuarticSecondPolar.Gradient (E (dataWidth side)),
      y.2.2 = 0 ∧ embedding (dataWidth side) y = x := Iff.rfl

theorem canonical_inside (x : Position side) :
    QuarticNativeSecond.profile (dataWidth side) x ∈ allowed side := by
  apply (member_iff _).mpr
  exact ⟨_,rfl,rfl⟩

theorem forced_inside (clauses : List (Clause side)) (j : Channel) (copy : Bool) (f : Position side → Label side)
    (holds : Holds clauses j copy f) (origin : f 0 = 0) (x : Position side) :
    second f x ∈ allowed side := by
  obtain ⟨L,repr⟩ := second_offsets clauses j copy f holds origin
  let W := allowed side
  change second f x ∈ W
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (second f x)).mp
  intro ℓ present
  have kill := (Submodule.mem_dualAnnihilator (W := W) ℓ).mp present
  have note : secondSupport ℓ := fun g zero => kill _ ((member_iff _).mpr ⟨g,zero,rfl⟩)
  have value (y : Position side) : ℓ (QuarticNativeSecond.profile (dataWidth side) y) = 0 :=
    kill _ (canonical_inside y)
  let R := ℓ.comp L
  have units : QuarticFirstGuardRows.unitDirections (firstWidth side) ⊆ R.ker := by
    intro a belongs
    have δ := holds a (unit_nonzero a belongs) _ (.secondUnit a belongs ℓ note) 0
    change ℓ (QuarticJointGuards.delta a (second f) 0) = 0 at δ
    have off : second f 0 = 0 := congrArg (fun y : Label side => y.2.2) origin
    rw [QuarticJointGuards.delta_zero a _ off,repr a,map_add,value,zero_add] at δ
    exact δ
  have every : (⊤ : Submodule Bit (Position side)) ≤ R.ker :=
    QuarticPrimaryLayout.unit_span (firstWidth side) ▸ Submodule.span_le.mpr units
  have tested : ℓ (L x) = 0 := every Submodule.mem_top
  rw [repr x,map_add,value,tested,add_zero]

end RSGPaper.QuarticSecondSupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticNormalizationSecond

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizationData
open QuarticNativeWitnessSpace
open QuarticNativeSecond
open QuarticSecondCorrection
open QuarticLocalProfiles
open QuarticProjectedData
open QuarticFieldCoordinates

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

abbrev EAt (side : ℕ) := E (dataWidth side)
abbrev Grad (side : ℕ) := QuarticSecondPolar.Gradient (EAt side)

def location (v : QuarticSecondPolar.Position (EAt side)) : Position side :=
  ((positionFields (dataWidth side)).symm v,0,0)

theorem projection_location (v : QuarticSecondPolar.Position (EAt side)) :
    projection (dataWidth side) (location v) = v := (positionFields (dataWidth side)).apply_symm_apply v

theorem first_polar_zero (v w : QuarticSecondPolar.Position (EAt side)) :
    QuarticFirstPolar.polar (location v) (location w) = 0 := by
  simp [location,QuarticFirstPolar.polar,CubicGauge.dot]

theorem padding_read (v : EAt side) (padded : v ∈ padding (dataWidth side)) :
    readField v = (0 : Data side) := by
  obtain ⟨z,rfl⟩ := padded
  funext i
  change (coordinates (fieldWidth (dataWidth side)) _).symm
    (coordinates (fieldWidth (dataWidth side)) _ ((splitCube (dataWidth side) (dataWidth side+3)).symm (0,z)))
      (i.castAdd (dataWidth side+3)) = 0
  rw [LinearEquiv.symm_apply_apply]
  simp [splitCube]

def insertSecond (side : ℕ) : Grad side →ₗ[Bit] Label side :=
  (LinearMap.inr Bit _ _).comp ((LinearMap.inr Bit _ _).comp (embedding (dataWidth side)))

def insertZ (side : ℕ) : EAt side →ₗ[Bit] Grad side :=
  (LinearMap.inr Bit _ _).comp (LinearMap.inl Bit _ _)

def insertJ (side : ℕ) : QuarticSecondPolar.Dual (EAt side) →ₗ[Bit] Grad side :=
  LinearMap.inl Bit _ _

theorem field_larger (side : ℕ) : ∃ x : EAt side, x ≠ 0 ∧ x ≠ 1 := by
  let n := 2*dataWidth side+2
  have size : fieldWidth (dataWidth side) = n+1 := by unfold n fieldWidth; omega
  change ∃ x : BinaryField (fieldWidth (dataWidth side)), x ≠ 0 ∧ x ≠ 1
  rw [size]
  exact QuarticCopySpan.field_larger n (by unfold n; omega)

theorem second_constants (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (q : Position side) (allowed : q ∈ QuarticSecondSupport.allowed side) :
    ((0,0,q) : Label side) ∈ constants S := by
  have from_pair (a b : Position side) (no_data : read side a = 0)
      (no_first : QuarticFirstPolar.polar b a = 0) (g : Grad side)
      (value : nativePolar (dataWidth side) b a = embedding (dataWidth side) g) :
      insertSecond side g ∈ constants S := by
    change (fun _ => (0,0,embedding (dataWidth side) g)) ∈ S
    have report : Δ a (Δ b f) = fun _ => (0,0,embedding (dataWidth side) g) := by
      funext x
      rw [double_shape f p L shape,data_double,no_data,delta_zero_dir,no_first,value]
    rw [← report]
    exact closed _ (start b) a
  let out := (constants S).comap (insertSecond side)
  have fullZ : (⊤ : Submodule Bit (EAt side)) ≤ out.comap (insertZ side) := by
    rw [← padding_polars (dataWidth side)]
    apply Submodule.span_le.mpr
    rintro _ ⟨r,small_r,s,small_s,rfl⟩
    let a := location (side := side) (s,0,0)
    let b := location (side := side) (r,0,0)
    have zero : read side a = 0 := by
      rw [← field_read a,jField,projection_location]
      exact padding_read s small_s
    have final : nativePolar (dataWidth side) b a =
        embedding (dataWidth side) (insertZ side (QuarticField.cubicPolar r s)) := by
      change embedding (dataWidth side)
        (QuarticSecondPolar.secondPolar (projection (dataWidth side) b) (projection (dataWidth side) a)) = _
      rw [show projection (dataWidth side) b = (r,0,0) from projection_location _,
        show projection (dataWidth side) a = (s,0,0) from projection_location _]
      congr 1
    exact from_pair a b zero (first_polar_zero _ _) _ final
  have fullJ : (⊤ : Submodule Bit (QuarticSecondPolar.Dual (EAt side))) ≤ out.comap (insertJ side) := by
    rw [← QuarticFieldDualSpan.forms_span (basis (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)) (field_larger side)]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,α,rfl⟩
    let a := location (side := side) (0,α,0)
    let b := location (side := side) (u,0,0)
    have zero : read side a = 0 := by
      rw [← field_read a,jField,projection_location]
      exact field_zero
    have final : nativePolar (dataWidth side) b a =
        embedding (dataWidth side) (insertJ side (α.comp (QuarticSecondPolar.fieldPolar u))) := by
      change embedding (dataWidth side)
        (QuarticSecondPolar.secondPolar (projection (dataWidth side) b) (projection (dataWidth side) a)) = _
      rw [show projection (dataWidth side) b = (u,0,0) from projection_location _,
        show projection (dataWidth side) a = (0,α,0) from projection_location _]
      congr 1
      simp [QuarticSecondPolar.secondPolar,insertJ]
    exact from_pair a b zero (first_polar_zero _ _) _ final
  obtain ⟨⟨j,z,n⟩,zero,rfl⟩ := (QuarticSecondSupport.member_iff q).mp allowed
  change n = 0 at zero
  subst n
  have j_mem : insertJ side j ∈ out := fullJ Submodule.mem_top
  have z_mem : insertZ side z ∈ out := fullZ Submodule.mem_top
  have summed : insertJ side j+insertZ side z ∈ out := out.add_mem j_mem z_mem
  have equal : insertJ side j+insertZ side z = ((j,z,0) : Grad side) := by
    change (j,0,0)+(0,z,0) = _
    simp
  rwa [equal] at summed

theorem label_constants (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (degree : QuarticDataTensor.HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticSliceRead.QuarticEntries p weight) (positive : 0 < side) (z : Label side)
    (allowed : z.2.2 ∈ QuarticSecondSupport.allowed side) : z ∈ constants S := by
  have data := all_data_constants S closed f start p L shape degree weight entries positive z.1
  have one := QuarticNormalizationFirst.first_constants S closed f start p L shape z.2.1
  have two := second_constants S closed f start p L shape z.2.2 allowed
  have sum := (constants S).add_mem ((constants S).add_mem data one) two
  have equal : ((z.1,0,0) : Label side)+(0,z.2.1,0)+(0,0,z.2.2) = z := by
    rcases z with ⟨data,F1,F2⟩
    simp
  rwa [equal] at sum

end RSGPaper.QuarticNormalizationSecond

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticClauseOffset

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticAuxJoint
open QuarticCoreHyperplane
open QuarticDataTensor
open QuarticAssignmentRead
open QuarticFixedRows
open QuarticProjectedData

variable {side : ℕ}

def offset (p : QuarticSliceRead.Potential side) (u : Data side) : Data side :=
  QuarticJointGuards.delta u (gradient p) (read side (b u))

theorem score (p : QuarticSliceRead.Potential side) (degree : HomogeneousBound p) (guarded : Constrained p)
    (supported : ∀ S : Finset (Fin (dataWidth side)),
      p S ≠ 0 → Set.InjOn (group side) (S : Set (Fin (dataWidth side))))
    (slot : Slot side) (negative : Bool) :
    dot (literal slot negative) (offset p (literal slot negative)) =
      assignment p slot + if negative then 1 else 0 := by
  unfold offset
  rw [reads_b]
  exact reads_assignment p degree guarded supported slot negative

theorem false_literal (p : QuarticSliceRead.Potential side) (degree : HomogeneousBound p)
    (guarded : Constrained p)
    (supported : ∀ S : Finset (Fin (dataWidth side)),
      p S ≠ 0 → Set.InjOn (group side) (S : Set (Fin (dataWidth side))))
    (slot : Slot side) (negative : Bool)
    (guard_rows : let u := literal slot negative
      ∀ (ℓ : Data side →ₗ[Bit] Bit) (ann : Ann u ℓ) (x : Position side),
        QuarticAuxSlope.measured p u ℓ (read side x) +
          QuarticAuxJoint.row u ℓ ann (QuarticJointGuards.delta (a u) (firstProfile side) x) = 0)
    (eval_false : assignment p slot + (if negative then 1 else 0) = 0) :
    offset p (literal slot negative) ∈ contracted p (literal slot negative) := by
  have entries := quartic_entries p guarded supported
  apply (QuarticContractedHyperplane.literal_membership p degree _ entries slot negative _).mpr
  constructor
  · rw [score p degree guarded supported slot negative,eval_false]
  · exact determines_aux p degree _ entries (literal slot negative) ⟨slot,negative,rfl⟩ guard_rows

end RSGPaper.QuarticClauseOffset

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticLocalStabilizer

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticLocalProfiles
open QuarticFirstPolar
open QuarticGuardRows
open QuarticCanonicalProfiles

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

structure Residual (h : Position side → Label side) : Prop where
  quadratic : ∀ a x, (Δ a h x).2 = 0
  constantData : ∀ a x, (Δ a h x).1 = (Δ a h 0).1
  orthogonal : ∀ a x, dot (QuarticProjectedData.read side a) (Δ a h x).1 = 0

def expression (w : Slot side → Bit) (ε : Bit) (b : Position side) (h : Position side → Label side) :
    Position side → Label side := ε•native w + Δ b (native w) + h

theorem delta_smul {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B] (t : Bit) (f : A → B) (a x : A) :
    Δ a (t•f) x = t•Δ a f x := by
  simp only [QuarticJointGuards.delta,Pi.smul_apply,smul_add]

theorem delta_expression (w : Slot side → Bit) (ε : Bit) (a b x : Position side) (h : Position side → Label side) :
    Δ a (expression w ε b h) x =
      ε•Δ a (native w) x + Δ a (Δ b (native w)) x + Δ a h x := by
  unfold expression
  rw [QuarticAffineDifference.adding,QuarticAffineDifference.adding,delta_smul]

theorem polar_symm (a b : Position side) : polar a b = polar b a := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change (s•y+t•v,s•x+t•u,dot u y+dot x v) = (t•v+s•y,t•u+s•x,dot x v+dot u y)
  exact Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))

theorem epsilon_zero (w : Slot side → Bit) (a b : Position side) (h : Position side → Label side)
    (residual : Residual h) (fixes : Δ a (expression w 0 b h) 0 = 0) (x : Position side) :
    Δ a (expression w 0 b h) x = 0 := by
  have fixed_quads := congrArg (fun y : Label side => y.2) fixes
  rw [delta_expression,zero_smul,zero_add] at fixed_quads
  change (Δ a (Δ b (firstProfile side)) 0,Δ a (Δ b (QuarticNativeSecond.profile (dataWidth side))) 0) +
    (Δ a h 0).2 = 0 at fixed_quads
  rw [first_double,second_double,residual.quadratic,add_zero] at fixed_quads
  have first : polar b a = 0 := congrArg Prod.fst fixed_quads
  have second : QuarticSecondCorrection.nativePolar (dataWidth side) b a = 0 := congrArg Prod.snd fixed_quads
  have fixed_data := congrArg (fun y : Label side => y.1) fixes
  rw [delta_expression,zero_smul,zero_add] at fixed_data
  change Δ a (Δ b (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w))) 0+(Δ a h 0).1 = 0 at fixed_data
  rw [kills_data_at_second_polar _ a b 0 second,zero_add] at fixed_data
  rw [delta_expression,zero_smul,zero_add]
  apply Prod.ext
  · change Δ a (Δ b (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w))) x+(Δ a h x).1 = 0
    rw [kills_data_at_second_polar _ a b x second,residual.constantData a x,fixed_data,add_zero]
  · change (Δ a (Δ b (firstProfile side)) x,Δ a (Δ b (QuarticNativeSecond.profile (dataWidth side))) x) +
      (Δ a h x).2 = 0
    rw [first_double,second_double,first,second,residual.quadratic,add_zero]
    rfl

theorem commute_differences {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (a b x : A) (f : A → B) : Δ a (Δ b f) x = Δ b (Δ a f) x := by
  unfold QuarticJointGuards.delta
  rw [add_assoc x a b,add_comm a b,← add_assoc x b a]
  abel

theorem reading_endpoint {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B]
    (a b : A) (f : A → B) : Δ a f 0+Δ a (Δ b f) 0 = Δ a f b := by
  rw [commute_differences a b]
  change Δ a f 0+(Δ a f (0+b)+Δ a f 0) = Δ a f b
  rw [zero_add,add_comm (Δ a f b) (Δ a f 0),QuarticCayley.cancel_twice]

end RSGPaper.QuarticLocalStabilizer

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticClauseAdjustment

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizationData
open QuarticNativeWitnessSpace
open QuarticCancellation
open QuarticDataTensor
open QuarticSecondCorrection
open QuarticProjectedData
open QuarticLocalStabilizer (polar_symm reading_endpoint)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem adjusts_clause (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticSliceRead.QuarticEntries p weight) (positive : 0 < side)
    (origin : f 0 = 0) (support : ∀ x, (f x).2.2 ∈ QuarticSecondSupport.allowed side)
    (u : Data side) (data_offset : QuarticClauseOffset.offset p u ∈ QuarticCoreHyperplane.contracted p u)
    (second_offset : (f (a u)).2.2 = nativePolar (dataWidth side) (a u) (b u)) :
    ∃ h ∈ S, (f+h) 0 = 0 ∧ (f+h) (a u) = 0 ∧
      ∀ x, (Δ (a u) (f+h) x).2.1 = QuarticFirstPolar.polar (a u) x := by
  let theDir := a u
  let theOffset := b u
  let D := QuarticCanonicalData.profile p
  have data_inside : QuarticClauseOffset.offset p u ∈ attainable S theDir := by
    apply can_cancel S closed f start p L shape degree weight entries positive
    change QuarticClauseOffset.offset p u ∈ QuarticCoreHyperplane.contracted p (read side theDir)
    rw [reads_a]
    exact data_offset
  obtain ⟨k,k_mem,k0,k_quad,k_end⟩ := data_inside
  let v := Δ theOffset f
  have v_mem : v ∈ S := start theOffset
  have v0 : v 0 = f theOffset := QuarticJointGuards.delta_zero theOffset f origin
  have c_mem : (fun _ => v 0) ∈ S := by
    apply QuarticNormalizationSecond.label_constants S closed f start p L shape degree weight entries positive
    change (v 0).2.2 ∈ QuarticSecondSupport.allowed side
    rw [v0]
    exact support theOffset
  let h := v+(fun _ => v 0)+k
  have h_mem : h ∈ S := S.add_mem (S.add_mem v_mem c_mem) k_mem
  have root : (f+h) 0 = 0 := by
    change f 0+(v 0+v 0+k 0) = 0
    rw [origin,k0,QuarticCayley.double,add_zero,add_zero]
  have expands (x : Position side) : Δ theDir (f+h) x =
      Δ theDir f x+Δ theDir (Δ theOffset f) x+Δ theDir k x := by
    unfold h v
    rw [QuarticAffineDifference.adding,QuarticAffineDifference.adding,QuarticAffineDifference.adding]
    have zero : Δ theDir (fun _ : Position side => Δ theOffset f 0) x = 0 := QuarticCayley.double _
    rw [zero,add_zero,add_assoc]
  have sub_first (x : Position side) :
      (Δ theDir (f+h) x).2.1 = QuarticFirstPolar.polar theDir x := by
    rw [expands,double_shape f p L shape]
    have first : (Δ theDir f x).2.1 =
        firstProfile side theDir+QuarticFirstPolar.polar theDir x := by
      have lhs := congrArg (fun z : Label side => z.2.1) (shape (x+theDir))
      have rhs := congrArg (fun z : Label side => z.2.1) (shape x)
      calc
        _ = firstProfile side (x+theDir)+firstProfile side x := congrArg₂ (·+·) lhs rhs
        _ = _ := QuarticNativeCorrection.canonical_difference (mask side) theDir x
    have killed : (Δ theDir k x).2.1 = 0 := by
      change (k (x+theDir)).2.1+(k x).2.1 = 0
      rw [show (k (x+theDir)).2.1 = 0 from congrArg Prod.fst (k_quad _),
        show (k x).2.1 = 0 from congrArg Prod.fst (k_quad _),add_zero]
    change (Δ theDir f x).2.1+QuarticFirstPolar.polar theOffset theDir+(Δ theDir k x).2.1 = _
    rw [first,killed,add_zero,polar_symm theOffset theDir]
    have offset : firstProfile side theDir = QuarticFirstPolar.polar theDir theOffset := first_offset u
    rw [offset,add_right_comm,QuarticCayley.double,zero_add]
  have end_derivative : Δ theDir (f+h) 0 = 0 := by
    apply Prod.ext
    · rw [expands,double_shape f p L shape]
      have read_f : (Δ theDir f 0).1 = Δ theDir D 0 := by
        have lhs := congrArg Prod.fst (shape ((0 : Position side)+theDir))
        have rhs := congrArg Prod.fst (shape (0 : Position side))
        exact congrArg₂ (·+·) lhs rhs
      change (Δ theDir f 0).1+Δ theDir (Δ theOffset D) 0+(Δ theDir k 0).1 = 0
      rw [read_f,reading_endpoint]
      have given : Δ theDir D theOffset = QuarticClauseOffset.offset p u := by
        unfold D QuarticClauseOffset.offset
        rw [QuarticCanonicalData.profile_delta,reads_a]
      have landed : (Δ theDir k 0).1 = QuarticClauseOffset.offset p u := by
        rw [QuarticJointGuards.delta_zero theDir k k0,k_end]
      rw [given,landed,QuarticCayley.double]
    · apply Prod.ext
      · rw [sub_first]
        exact map_zero (QuarticGuardRows.firstPolarMap theDir)
      · rw [expands,double_shape f p L shape]
        have read_f : (Δ theDir f 0).2.2 = (f theDir).2.2 :=
          congrArg (fun y : Label side => y.2.2) (QuarticJointGuards.delta_zero theDir f origin)
        have end_k : (Δ theDir k 0).2.2 = 0 := by
          rw [QuarticJointGuards.delta_zero theDir k k0]
          exact congrArg Prod.snd (k_quad _)
        change (Δ theDir f 0).2.2+nativePolar (dataWidth side) theOffset theDir+(Δ theDir k 0).2.2 = 0
        rw [read_f,show (f theDir).2.2 = _ from second_offset,polar_comm _ theOffset theDir,end_k,
          QuarticCayley.double,add_zero]
  rw [QuarticJointGuards.delta_zero theDir _ root] at end_derivative
  exact ⟨h,h_mem,root,end_derivative,sub_first⟩

theorem nonzero_first_polar (u : Data side) :
    ∃ x : Position side, QuarticFirstPolar.polar (a u) x ≠ 0 := by
  let i : Fin (firstWidth side) := ⟨0,by have width := geometric_width side; omega⟩
  let x := QuarticFirstCorrection.uAxis i
  refine ⟨x,fun zero => ?_⟩
  rcases (QuarticFirstPolar.kernel_of_high_bit (a u) x rfl).mp zero with off | same
  · have h := congrArg (fun p : Position side => p.1 i) off
    change indicator {i} i = 0 at h
    simp [indicator] at h
  · have h := congrArg (fun p : Position side => p.2.2) same
    exact (by decide : (0 : Bit) ≠ 1) h

end RSGPaper.QuarticClauseAdjustment

end

section

set_option autoImplicit false
set_option maxHeartbeats 1690000

noncomputable section

namespace RSGPaper.QuarticColoredEdgeKernel

open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticProfileKernel
open QuarticGroupLifts
open QuarticWitnessKernel
open QuarticLabelAction
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

theorem pure_injective : Function.Injective (@pureAut d r) := by
  intro f g equal
  funext i x
  let v : Vertex d r := (Pi.single i x,0)
  have h := congrArg (fun p : Equiv.Perm (Vertex d r) => (p v).2 i) equal
  change (0 : Lab (width r i))+f i (v.1 i) = 0+g i (v.1 i) at h
  have at_i : v.1 i = x := by simp [v]
  rwa [at_i,zero_add,zero_add] at h

theorem derivative_zero (R : Rules d r) (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
    (directions : ∀ j, (R.geometry j).Nonempty) (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤)
    (σ : IdxType (baseGraph (palette R)) .full → GraphAut (baseGraph (palette R)))
    (system : IsSystem (baseGraph (palette R)) .full σ)
    (colors : ∀ i, (σ i).val ∈ colored (palette R))
    (f : Profiles d r) (member : pureAut f ∈ witnessGroup (baseGraph (palette R)) .full σ)
    (v : Vertex d r) (edge : (baseGraph (palette R)).Adj 0 v)
    (zero_root : pureAut f 0 = 0) (zero_end : pureAut f v = v) :
    ∀ i, delta (v.1 i) (f i) = 0 := by
  let G := baseGraph (palette R)
  let e : G.edgeSet := ⟨s(0,v),edge⟩
  let k := σ (.inr e)
  let h : GraphAut G := ⟨pureAut f,QuarticWitnessProfiles.group_automorphisms G σ member⟩
  have fixed : actK G .full h (.inr e) = .inr e := by
    apply congrArg Sum.inr
    apply Subtype.ext
    change s(pureAut f 0,pureAut f v) = s(0,v)
    rw [zero_root,zero_end]
  have supports := (thm_3_2_supporting_subgroup_criterion G .full).2.1 σ system
  have commute := supports.2 h member (.inr e)
  rw [fixed] at commute
  have group_eq : k.val * pureAut f = pureAut f * k.val := by
    have arr := congrArg (fun p : GraphAut G => p*h) commute
    have equality : k*h = h*k := by simpa only [mul_assoc,inv_mul_cancel,mul_one] using arr
    exact congrArg (fun p : GraphAut G => p.val) equality
  obtain ⟨a,q,action⟩ := action_in_factors R k.val (colors (.inr e)) spans directions rows_span
  have reverse : k.val 0 = v := ((system.1 (.inr e)).2.2 0 v rfl).1
  have pos_eq : a = v.1 := by
    have read := congrArg Prod.fst reverse
    change (k.val (0 : Vertex d r)).1 = v.1 at read
    rw [action,act_apply] at read
    change (0 : Positions d)+a = v.1 at read
    rwa [zero_add] at read
  have conjugate : k.val * pureAut f * k.val⁻¹ = pureAut f := by
    rw [group_eq,mul_assoc,mul_inv_cancel,mul_one]
  rw [action,conjugation] at conjugate
  have profiles := (@pure_injective d r) conjugate
  intro i
  have point := congrFun profiles i
  change QuarticWitnessKernel.translate (a i) (f i) = f i at point
  rw [read_translate] at point
  have vanish : delta (a i) (f i) = 0 := add_left_cancel (point.trans (add_zero _).symm)
  rwa [pos_eq] at vanish

end RSGPaper.QuarticColoredEdgeKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNormalizedModel

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizeGuards
open QuarticGuardTable
open QuarticGuardLaws
open QuarticDataTensor
open QuarticNormalizationData
open QuarticProjectedData
open QuarticGraphSteps (Channel)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

structure Model (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (f : Profile (posWidth side) (labWidth side)) where
  center : Position side
  potential : Coefficients (dataWidth side)
  correction : Position side →ₗ[Bit] Position side
  keeps : Holds clauses channel copy (QuarticNormalizeProfile.centered (decode f) center)
  shape : Shape (QuarticNormalizeProfile.centered (decode f) center) potential correction
  rows : QuarticFixedRows.Constrained potential
  grouped : ∀ T, potential T ≠ 0 → Set.InjOn (group side) (T : Set (Fin (dataWidth side)))
  degree : HomogeneousBound potential
  output_support : ∀ x, (QuarticNormalizeProfile.centered (decode f) center x).2.2 ∈
    QuarticSecondSupport.allowed side

variable {clauses : List (Clause side)} {channel : Channel} {copy : Bool}
  {f : Profile (posWidth side) (labWidth side)}

def Model.profile (m : Model clauses channel copy f) : Position side → Label side :=
  QuarticNormalizeProfile.centered (decode f) m.center

theorem Model.origin (m : Model clauses channel copy f) : m.profile 0 = 0 := by
  unfold Model.profile QuarticNormalizeProfile.centered
  rw [zero_add,QuarticCayley.double]

theorem origin_decode (h : f 0 = 0) : decode f (0 : Position side) = 0 := by
  simp [decode,h]

theorem exists_model (held : Holds clauses channel copy (decode f)) (origin : f 0 = 0) :
    Nonempty (Model clauses channel copy f) := by
  obtain ⟨c,p,first_law,data_law,fixed,groups,degree⟩ :=
    normalizes clauses channel copy (decode f) held (origin_decode origin)
  let g := QuarticNormalizeProfile.centered (decode f) c
  have g0 : g 0 = 0 := by
    change decode f (0+c)+decode f c = 0
    rw [zero_add,QuarticCayley.double]
  have keeps : Holds clauses channel copy g := centered_preserves clauses channel copy (decode f) held c
  obtain ⟨L,second_law⟩ := second_offsets clauses channel copy g keeps g0
  have shape : Shape g p L := by
    intro x
    apply Prod.ext
    · exact congrFun data_law x
    · exact Prod.ext (congrFun first_law x) (second_law x)
  exact ⟨⟨c,p,L,keeps,shape,fixed,groups,degree,QuarticSecondSupport.forced_inside clauses channel copy g keeps g0⟩⟩

theorem Model.first_difference (m : Model clauses channel copy f) (a x : Position side) :
    (Δ a m.profile x).2.1 = Δ a (firstProfile side) x := by
  have left := congrArg (fun z : Label side => z.2.1) (m.shape (x+a))
  have right := congrArg (fun z : Label side => z.2.1) (m.shape x)
  exact congrArg₂ (·+·) left right

theorem Model.data_difference (m : Model clauses channel copy f) (a x : Position side) :
    (Δ a m.profile x).1 = Δ a (QuarticCanonicalData.profile m.potential) x := by
  exact congrArg₂ (·+·) (congrArg Prod.fst (m.shape (x+a))) (congrArg Prod.fst (m.shape x))

theorem clause_direction_nonzero (u : Data side) : a u ≠ 0 := by
  intro equal
  have h := congrArg (fun v : Position side => v.2.2) equal
  exact (by decide : (1 : Bit) ≠ 0) h

theorem Model.clause_second (m : Model clauses channel false f) (c : Clause side) (present : c ∈ clauses) :
    let u := clauseInput (c channel)
    (m.profile (a u)).2.2 = QuarticSecondCorrection.nativePolar (dataWidth side) (a u) (b u) := by
  let u := clauseInput (c channel)
  change second m.profile (a u) = _
  apply QuarticSecondJoint.forced_offset u (second m.profile) (congrArg (fun z : Label side => z.2.2) m.origin)
  intro ℓ
  refine ⟨QuarticSecondJoint.row u ℓ,QuarticSecondJoint.row_read u ℓ,fun x => ?_⟩
  have test := m.keeps _ (clause_direction_nonzero u) _ (.secondClause c present rfl ℓ) x
  change ℓ (Δ (a u) (second m.profile) x)+QuarticSecondJoint.row u ℓ (Δ (a u) m.profile x).2.1 = 0 at test
  rwa [m.first_difference] at test

theorem Model.aux_checks (m : Model clauses channel false f) (c : Clause side) (present : c ∈ clauses)
    (slot : Slot side) (sign : Bool) (active : c channel = some (slot,sign))
    (ℓ : Data side →ₗ[Bit] Bit) (ann : QuarticAuxJoint.Ann (literal slot sign) ℓ) (x : Position side) :
    let u := literal slot sign
    QuarticAuxSlope.measured m.potential u ℓ (read side x) +
      QuarticAuxJoint.row u ℓ ann (Δ (a u) (firstProfile side) x) = 0 := by
  let u := literal slot sign
  have seen := m.keeps _ (clause_direction_nonzero u) _ (.auxiliaryClause c present rfl slot sign active ℓ ann) x
  change ℓ (QuarticCoreProjection.auxPart side ((Δ (a u) m.profile x).1)) +
    QuarticAuxJoint.row u ℓ ann (Δ (a u) m.profile x).2.1 = 0 at seen
  rw [m.first_difference,m.data_difference,QuarticCanonicalData.profile_delta,reads_a] at seen
  exact seen

end RSGPaper.QuarticNormalizedModel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1840000

noncomputable section

namespace RSGPaper.QuarticRawStabilizer

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticCanonicalResidual
open QuarticLocalStabilizer

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem raw_to_native (f : Profile (posWidth side) (labWidth side)) (a x : Pos (posWidth side)) :
    (layout side).label (delta a f x) =
      Δ ((layout side).position a) (decode f) ((layout side).position x) := by
  have h := congrFun (decode_delta a f) ((layout side).position x)
  rwa [read_decode] at h

theorem native_to_raw (f : Profile (posWidth side) (labWidth side)) (a x : Position side) :
    Δ a (decode f) x =
      (layout side).label (delta ((layout side).position.symm a) f ((layout side).position.symm x)) := by
  have h := raw_to_native f ((layout side).position.symm a) ((layout side).position.symm x)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem native_residual (h : Profile (posWidth side) (labWidth side))
    (belongs : h ∈ primarySpace side) : Residual (decode h) := by
  obtain ⟨degree,score⟩ := belongs
  constructor
  · intro a x
    rw [native_to_raw]
    exact (show QuarticResidualProfile.conditions (dataOut side) (quadOut side) h from degree).2 _ _
  · intro a x
    rw [native_to_raw,native_to_raw,map_zero]
    exact QuarticResidualProfile.data_constant (dataOut side) (quadOut side) h degree _ _
  · intro a x
    rw [native_to_raw]
    have tested := score ((layout side).position.symm a) ((layout side).position.symm x)
    change dotLinear (QuarticProjectedData.read side ((layout side).position ((layout side).position.symm a)))
      ((layout side).label (delta ((layout side).position.symm a) h ((layout side).position.symm x))).1 = 0 at tested
    rw [LinearEquiv.apply_symm_apply,dotLinear_read] at tested
    exact tested

theorem decode_expression (w : Slot side → Bit) (ε : Bit) (b : Pos (posWidth side))
    (h : Profile (posWidth side) (labWidth side)) :
    decode (ε•primaryProfile w + delta b (primaryProfile w)+h) =
      expression w ε ((layout side).position b) (decode h) := by
  have base : decode (primaryProfile w) = native w := decode_encode _
  have inner := decode_delta b (primaryProfile w)
  rw [base] at inner
  funext x
  change (layout side).label
      (ε•primaryProfile w ((layout side).position.symm x) +
        delta b (primaryProfile w) ((layout side).position.symm x) + h ((layout side).position.symm x)) =
    ε•native w x+Δ ((layout side).position b) (native w) x+decode h x
  rw [map_add,map_add,map_smul]
  change ε•decode (primaryProfile w) x+decode (delta b (primaryProfile w)) x+decode h x = _
  rw [base,inner]

theorem fixes_native (f : Profile (posWidth side) (labWidth side)) (a : Pos (posWidth side))
    (zero : delta a f 0 = 0) :
    Δ ((layout side).position a) (decode f) 0 = 0 := by
  have h := raw_to_native f a 0
  rw [zero,map_zero,map_zero] at h
  exact h.symm

theorem commuting_at_primary (w : Slot side → Bit) (a b : Pos (posWidth side))
    (h : Profile (posWidth side) (labWidth side)) (inside : h ∈ primarySpace side)
    (fixes : delta a ((0 : Bit)•primaryProfile w+delta b (primaryProfile w)+h) 0 = 0)
    (x : Pos (posWidth side)) :
    delta a ((0 : Bit)•primaryProfile w+delta b (primaryProfile w)+h) x = 0 := by
  let f := (0 : Bit)•primaryProfile w+delta b (primaryProfile w)+h
  have fix := fixes_native f a fixes
  have repr : decode f = expression w 0 ((layout side).position b) (decode h) := decode_expression w 0 b h
  have processed := raw_to_native f a x
  rw [repr] at fix processed
  apply (layout side).label.injective
  rw [map_zero]
  exact processed.trans (epsilon_zero w _ _ _ (native_residual h inside) fix _)

theorem extra_derivative (a b x : Pos 1) (h : Profile 1 1)
    (inside : h ∈ extraSpace) (ε : Bit) :
    delta a (ε•(id : Profile 1 1)+delta b (id : Profile 1 1)+h) x = ε•a := by
  have const : delta b (id : Profile 1 1) = fun _ => b := funext (extra_delta b)
  have no : delta a h x = 0 :=
    (show QuarticResidualProfile.conditions (0 : Lab 1 →ₗ[Bit] Lab 1) LinearMap.id h from inside).2 a x
  rw [map_add,map_add,map_smul,const,QuarticResidualProfile.delta_const,
    Pi.add_apply,Pi.add_apply,Pi.smul_apply,extra_delta,Pi.zero_apply,no,add_zero,add_zero]

end RSGPaper.QuarticRawStabilizer

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticSufficiency

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticCanonicalWitness
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticRootAction
open QuarticRawStabilizer
open QuarticCanonicalResidual
open QuarticStepUniqueness (compares_marker guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses

variable {side : ℕ}

abbrev VertexAt (side : ℕ) := Vertex (fun _ => posWidth side) (fun _ => labWidth side)

theorem vanishes_everywhere (w : Channel → Slot side → Bit) (f : ProfilesAt side)
    (rep : Representation w 0 f) (p : PositionsAt side) (fixed : ∀ i, delta (p i) (f i) 0 = 0) :
    ∀ i x, delta (p i) (f i) x = 0 := by
  intro i x
  obtain ⟨b,h,inside,rfl_f⟩ := rep i
  have at_zero := fixed i
  rcases i with ⟨j,copy⟩ | i
  · have normal : f (primary j copy) = (0 : Bit)•primaryProfile (w j)+delta b (primaryProfile (w j))+h := rfl_f
    rw [normal] at at_zero ⊢
    exact commuting_at_primary (w j) _ b h inside at_zero x
  · have normal : f (.inr i) = (0 : Bit)•(id : Profile 1 1)+delta b (id : Profile 1 1)+h := rfl_f
    rw [normal,extra_derivative _ b x h inside,zero_smul]

theorem translation_commutes (f : ProfilesAt side) (v : VertexAt side)
    (vanishes : ∀ i x, delta (v.1 i) (f i) x = 0) :
    QuarticCayley.translation v * pureAut f = pureAut f * QuarticCayley.translation v := by
  apply Equiv.ext
  intro q
  apply Prod.ext
  · rfl
  · funext i
    have zero := vanishes i (q.1 i)
    change f i (q.1 i)+f i (q.1 i+v.1 i) = 0 at zero
    have unchanged : f i (q.1 i) = f i (q.1 i+v.1 i) :=
      add_right_cancel (zero.trans (QuarticCayley.double _).symm)
    change v.2 i+(q.2 i+f i (q.1 i)) = v.2 i+q.2 i+f i (v.1 i+q.1 i)
    rw [add_assoc,add_comm (v.1 i),← unchanged]

theorem satisfiable_has_system (clauses : List (Clause side)) (w : Channel → Slot side → Bit)
    (sat : Satisfies clauses w) :
    let B := palette (QuarticGuardTable.rules clauses)
    let G := baseGraph B
    ∃ witness : IdxType G .full → GraphAut G, IsSystem G .full witness ∧ ∀ i, (witness i).val ∈ colored B := by
  let R := QuarticGuardTable.rules clauses
  let B := palette R
  let G := baseGraph B
  let H := QuarticWitnessKernel.support (residual w) ⊓ colored B
  let reverser (v : VertexAt side) : GraphAut G :=
    QuarticCayleySupport.translationAut (classify R) (classify_zero R) v
  have translated (v : VertexAt side) : QuarticCayley.translation v ∈ H :=
    ⟨QuarticWitnessKernel.contains_translation (residual w) v,
      QuarticCayley.translation_preserves (classify R) (classify_zero R) v⟩
  have all_aut : H ≤ GraphAut G := fun _ h => colored_base B h.2
  have active : NonemptyClauses clauses := by
    intro c inside
    obtain ⟨j,slot,sign,equal,_⟩ := sat c inside
    exact ⟨j,slot,sign,equal⟩
  obtain ⟨s,root,root_color,valid⟩ := vertex_witness clauses active w
  have s_in : s.val ∈ H := ⟨root.symm ▸ QuarticWitnessKernel.contains_root (residual w),root_color⟩
  have root_center (g : GraphAut G) (inside : g.val ∈ H) (fixes : g.val 0 = 0) : s*g = g*s := by
    obtain ⟨f,_,repr⟩ := QuarticWitnessKernel.at_root (residual w) g.val inside.1 fixes
    apply Subtype.ext
    change s.val*g.val = g.val*s.val
    rw [root,repr,← QuarticGenerators.pure_add,← QuarticGenerators.pure_add,add_comm]
  have edge_center (v : VertexAt side) (edge : G.Adj 0 v) (g : GraphAut G) (inside : g.val ∈ H)
      (fixes0 : g.val 0 = 0) (fixesV : g.val v = v) :
      reverser v*g = g*reverser v := by
    obtain ⟨f,allowed,repr⟩ := QuarticWitnessKernel.at_root (residual w) g.val inside.1 fixes0
    have point (q : VertexAt side) (eq : g.val q = q) (i : Factor) : f i (q.1 i) = 0 := by
      have h := congrArg (fun p : VertexAt side => p.2 i) eq
      rw [repr] at h
      change q.2 i+f i (q.1 i) = q.2 i at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    have fixed (i : Factor) : delta (v.1 i) (f i) 0 = 0 := by
      have at_origin : f i 0 = 0 := point 0 fixes0 i
      change f i 0+f i (0+v.1 i) = 0
      rw [zero_add,at_origin,point v fixesV i,add_zero]
    have nonempty : rawColor R v ≠ none := by
      obtain ⟨i,here⟩ := edge
      change classify R (0+v) = some i at here
      rw [zero_add] at here
      intro h
      simp [classify,h] at here
    obtain ⟨step,fit⟩ := (raw_exists R v).mp nonempty
    obtain ⟨ε,h⟩ := QuarticWitnessKernel.representation (residual w) f allowed
    have is_rep : Representation w ε f := h
    have zero : ε = 0 := epsilon_from_edge clauses w sat ε f is_rep v.1 step fit.1 fit.2.1.symm fixed
    have vanish := vanishes_everywhere w f (zero ▸ is_rep) v.1 fixed
    apply Subtype.ext
    change QuarticCayley.translation v * g.val = g.val * QuarticCayley.translation v
    rw [repr]
    exact translation_commutes f v vanish
  obtain ⟨witness,system,supports⟩ := QuarticCayleySupport.system (classify R) (classify_zero R) H translated all_aut
    s s_in valid root_center edge_center
  exact ⟨witness,system,fun i => (supports i).2⟩

end RSGPaper.QuarticSufficiency

end

section

set_option autoImplicit false
set_option maxHeartbeats 2350000

noncomputable section

namespace RSGPaper.QuarticNecessity

open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPaletteGeometry
open QuarticPalette
open QuarticGuardTable
open QuarticCanonicalProfiles
open QuarticLiteralDirection
open QuarticChannelLayout
open QuarticSufficiency
open QuarticRootAction
open QuarticProfileKernel
open QuarticLabelAction
open QuarticNativeWitnessSpace
open QuarticLocalWitnessSpace
open QuarticNormalizedModel
open QuarticNormalizationData
open QuarticRawStabilizer
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

private theorem replacement_mem (clauses : List (Clause side)) (H : Subgroup (Equiv.Perm (VertexAt side)))
    (lifts : LiftsAll H) (f : ProfilesAt side) (original : pureAut f ∈ H)
    (j : Channel) (before : QuarticGuardLaws.Holds clauses j false (decode (f (primary j false))))
    (origin : f (primary j false) 0 = 0) (m : Model clauses j false (f (primary j false)))
    (positive : 0 < side) (adjustment : Position side → Label side)
    (inside : adjustment ∈ nativeSpace H j false) :
    encode (m.profile+adjustment)+f (primary j false) ∈ localSpace H (primary j false) := by
  let F := f (primary j false)
  let rawC := (layout side).position.symm m.center
  let z := decode F m.center
  let S := nativeSpace H j false
  have permitted : z.2.2 ∈ QuarticSecondSupport.allowed side :=
    QuarticSecondSupport.forced_inside clauses j false _ before (origin_decode origin) m.center
  have closed : DifferenceClosed S := fun g h a => native_closed H lifts j false g h a
  have starts (a : Position side) : Δ a m.profile ∈ S :=
    native_centered_derivative H lifts f original j false m.center a
  have entries := QuarticFixedRows.quartic_entries m.potential m.rows m.grouped
  have constant_mem : (fun _ => z) ∈ S :=
    QuarticNormalizationSecond.label_constants S closed m.profile starts
      m.potential m.correction m.shape m.degree _ entries positive z permitted
  have c_mem : (fun _ => F rawC) ∈ localSpace H (primary j false) := by
    change encode (fun _ => z) ∈ localSpace H (primary j false) at constant_mem
    have same : encode (fun _ : Position side => z) = fun _ => F rawC := by
      funext x
      simp [encode,z,decode,rawC]
    rwa [same] at constant_mem
  have raw_centered : QuarticNormalizeProfile.centered F rawC+F ∈ localSpace H (primary j false) :=
    center_adjustment (d := fun _ => posWidth side) (r := fun _ => labWidth side)
      H lifts f original (primary j false) rawC c_mem
  have centered : encode m.profile+F ∈ localSpace H (primary j false) := by
    change encode (QuarticNormalizeProfile.centered (decode F) m.center)+F ∈ _
    rw [encode_center]
    exact raw_centered
  have changed : encode adjustment ∈ localSpace H (primary j false) := inside
  have sum : encode (m.profile+adjustment) = encode m.profile+encode adjustment := map_add (encoding side) _ _
  change encode (m.profile+adjustment)+F ∈ _
  rw [sum,add_right_comm (encode m.profile) (encode adjustment) F]
  exact (localSpace H (primary j false)).add_mem centered changed

private def replace_first (f : ProfilesAt side) (next : Channel → Profile (posWidth side) (labWidth side)) :
    ProfilesAt side
  | .inl (j,false) => next j
  | i => f i

private theorem replaced_mem (H : Subgroup (Equiv.Perm (VertexAt side))) (f : ProfilesAt side)
    (inside : pureAut f ∈ H) (next : Channel → Profile (posWidth side) (labWidth side))
    (locally : ∀ j, next j+f (primary j false) ∈ localSpace H (primary j false)) :
    pureAut (replace_first f next) ∈ H := by
  apply replaces H f _ inside
  rintro (⟨j,copy⟩ | i)
  · cases copy
    · exact locally j
    · change f (primary j true)+f (primary j true) ∈ localSpace H (primary j true)
      rw [QuarticCayley.double]
      exact Submodule.zero_mem _
  · change f (.inr i)+f (.inr i) ∈ localSpace H (.inr i)
    rw [QuarticCayley.double]
    exact Submodule.zero_mem _

private theorem pure_from_values (f : ProfilesAt side) (v : VertexAt side)
    (zero : ∀ i, f i (v.1 i) = 0) : pureAut f v = v := by
  apply Prod.ext
  · rfl
  · funext i
    change v.2 i+f i (v.1 i) = v.2 i
    rw [zero,add_zero]

private theorem replaced_endpoints (f : ProfilesAt side) (next : Channel → Profile (posWidth side) (labWidth side))
    (c : Clause side) (original : ∀ i, f i 0 = 0)
    (zero : ∀ j, next j 0 = 0) (endpoints : ∀ j, next j (clauseDirections c j) = 0) :
    let v : VertexAt side := (clause (clauseDirections c),0)
    pureAut (replace_first f next) 0 = 0 ∧ pureAut (replace_first f next) v = v := by
  constructor
  · apply pure_from_values
    rintro (⟨j,copy⟩ | i)
    · cases copy
      · exact zero j
      · exact original _
    · exact original _
  · apply pure_from_values
    rintro (⟨j,copy⟩ | i)
    · cases copy
      · exact endpoints j
      · exact original _
    · exact original _

theorem canonical_needs_assignment (clauses : List (Clause side)) (positive : 0 < side)
    (σ : IdxType (baseGraph (palette (QuarticGuardTable.rules clauses))) .full →
      GraphAut (baseGraph (palette (QuarticGuardTable.rules clauses))))
    (system : IsSystem (baseGraph (palette (QuarticGuardTable.rules clauses))) .full σ)
    (colors : ∀ i, (σ i).val ∈ colored (palette (QuarticGuardTable.rules clauses))) :
    ∃ w : Channel → Slot side → Bit, Satisfies clauses w := by
  classical
  let R := QuarticGuardTable.rules clauses
  let G := baseGraph (palette R)
  let H := witnessGroup G .full σ
  have axis (j : Channel) : Submodule.span Bit (R.geometry j) = ⊤ :=
    QuarticPrimaryLayout.geometry_spans (layout side) (geometric_width side)
  have geometry (j : Channel) : (R.geometry j).Nonempty :=
    QuarticPrimaryLayout.geometry_nonempty (layout side) (geometric_width side)
  have row_space (j : Channel) : Submodule.span Bit (comparisonForms R j) = ⊤ :=
    QuarticPrimaryLayout.rows_span (layout side)
  have connected : G.Connected := QuarticPaletteGeometry.connected R axis geometry
  have lifts : LiftsAll H := fun a => QuarticGroupLifts.lift R connected axis geometry row_space σ system colors a
  let s := σ (.inl 0)
  have valid : ValidAt G (.inl 0) s := system.1 (.inl 0)
  obtain ⟨f,pure,origin⟩ := QuarticRootAction.pure_at_root R s.val (colors (.inl 0)) axis geometry row_space valid.2.2.1
  have marker_one := QuarticRootAction.active_marker R s.val f pure origin valid.2.2.2
  have original : pureAut f ∈ H := by
    rw [← pure_representation s.val f pure]
    exact Subgroup.subset_closure ⟨.inl 0,rfl⟩
  have laws (j : Channel) : QuarticGuardLaws.Holds clauses j false (decode (f (primary j false))) :=
    QuarticGuardLaws.root_holds clauses s.val (colors (.inl 0)) f pure origin marker_one j false
  let models (j : Channel) : Model clauses j false (f (primary j false)) :=
    Classical.choice (exists_model (laws j) (origin (primary j false)))
  let w (j : Channel) := QuarticAssignmentRead.assignment (models j).potential
  refine ⟨w,fun c present => ?_⟩
  by_contra clause_false
  let u (j : Channel) := clauseInput (c j)
  let S (j : Channel) := nativeSpace H j false
  have closed (j : Channel) : DifferenceClosed (S j) :=
    fun g given a => native_closed H lifts j false g given a
  have start (j : Channel) (a : Position side) : Δ a (models j).profile ∈ S j :=
    native_centered_derivative H lifts f original j false (models j).center a
  have entry (j : Channel) := QuarticFixedRows.quartic_entries (models j).potential (models j).rows (models j).grouped
  have offset_mem (j : Channel) :
      QuarticClauseOffset.offset (models j).potential (u j) ∈ QuarticCoreHyperplane.contracted (models j).potential (u j) := by
    cases at_j : c j with
    | none =>
      have empty : u j = 0 := by unfold u; rw [at_j]; rfl
      rw [empty,QuarticClauseOffset.offset,QuarticLocalProfiles.delta_zero_dir]
      exact Submodule.zero_mem _
    | some literalValue =>
      obtain ⟨slot,sign⟩ := literalValue
      have active : u j = literal slot sign := by unfold u; rw [at_j]; rfl
      rw [active]
      have fails : w j slot+(if sign then 1 else 0) = 0 := by
        have bit : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
        exact (bit _).resolve_right fun true_bit => clause_false ⟨j,slot,sign,at_j,true_bit⟩
      exact QuarticClauseOffset.false_literal (models j).potential (models j).degree (models j).rows (models j).grouped
        slot sign (fun ℓ ann x => (models j).aux_checks c present slot sign at_j ℓ ann x) fails
  have adjustments (j : Channel) : ∃ h ∈ S j,
      ((models j).profile+h) 0 = 0 ∧ ((models j).profile+h) (a (u j)) = 0 ∧
      ∀ x, (Δ (a (u j)) ((models j).profile+h) x).2.1 = QuarticFirstPolar.polar (a (u j)) x := by
    let m := models j
    exact QuarticClauseAdjustment.adjusts_clause (S j) (closed j) m.profile (start j) m.potential m.correction
      m.shape m.degree _ (entry j) positive m.origin m.output_support (u j) (offset_mem j) (m.clause_second c present)
  choose h mem root_end clause_end noncentral using adjustments
  let next (j : Channel) := encode ((models j).profile+h j)
  let after := replace_first f next
  have modifications (j : Channel) : next j+f (primary j false) ∈ localSpace H (primary j false) :=
    replacement_mem clauses H lifts f original j (laws j) (origin _) (models j) positive (h j) (mem j)
  have in_group : pureAut after ∈ H := replaced_mem H f original next modifications
  let v : VertexAt side := (clause (clauseDirections c),0)
  have fit : Matches R v (.clause (clauseDirections c)) := ⟨⟨c,present,rfl⟩,rfl,fun _ _ => rfl⟩
  have edge : G.Adj 0 v := by
    change ∃ k, classify R (0+v) = some k
    rw [zero_add]
    exact classify_of_match R v _ fit
  have zero (j : Channel) : next j 0 = 0 := by
    unfold next encode
    rw [map_zero,root_end j,map_zero]
  have at_endpoint (j : Channel) : next j (clauseDirections c j) = 0 := by
    unfold next encode clauseDirections
    rw [LinearEquiv.apply_symm_apply,clause_end j,map_zero]
  obtain ⟨fixes0,fixes_v⟩ := replaced_endpoints f next c origin zero at_endpoint
  have fixed_derivative := QuarticColoredEdgeKernel.derivative_zero R axis geometry row_space σ system colors after
    in_group v edge fixes0 fixes_v
  let j : Channel := 0
  let A := (layout side).position
  obtain ⟨x,different⟩ := QuarticClauseAdjustment.nonzero_first_polar (u j)
  have already_zero := congrFun (fixed_derivative (primary j false)) (A.symm x)
  change delta (A.symm (a (u j))) (encode ((models j).profile+h j)) (A.symm x) = 0 at already_zero
  have native_zero := native_to_raw (encode ((models j).profile+h j)) (a (u j)) x
  rw [decode_encode,already_zero,map_zero] at native_zero
  have test := noncentral j x
  rw [native_zero] at test
  exact different test.symm

end RSGPaper.QuarticNecessity

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticGraphReduction

open RSGRecognition
open QuarticGuardTable
open QuarticSufficiency
open QuarticCanonicalWitness
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphColors
open QuarticGraphSteps (binaryGeometry)
open QuarticUncoloredChart
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem full_iff_proved (clauses : List (Clause side)) (positive : 0 < side) :
    (∃ σ : IdxType (baseGraph (basePalette clauses)) .full → GraphAut (baseGraph (basePalette clauses)),
      IsSystem (baseGraph (basePalette clauses)) .full σ ∧ ∀ i, (σ i).val ∈ colored (basePalette clauses)) ↔
    ∃ w : QuarticGraphSteps.Channel → QuarticChannelLayout.Slot side → QuarticGraphSteps.Bit,
      Satisfies clauses w := by
  constructor
  · rintro ⟨σ,works,respects⟩
    exact QuarticNecessity.canonical_needs_assignment clauses positive σ works respects
  · rintro ⟨w,works⟩
    exact satisfiable_has_system clauses w works

end RSGPaper.QuarticGraphReduction

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  0 < side →
    ((∃ (σ :
        RSGPaper.IdxType
            (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticGraphReduction.basePalette clauses))
            RSGPaper.IndexKind.full →
          ↥(RSGRecognition.GraphAut
              (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticGraphReduction.basePalette clauses)))),
        RSGPaper.IsSystem
            (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticGraphReduction.basePalette clauses))
            RSGPaper.IndexKind.full σ ∧
          ∀
            (i :
              RSGPaper.IdxType
                (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticGraphReduction.basePalette clauses))
                RSGPaper.IndexKind.full),
            ↑(σ i) ∈ RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticGraphReduction.basePalette clauses)) ↔
      ∃ (w :
        RSGPaper.QuarticGraphSteps.Channel → RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
        RSGPaper.QuarticSufficiency.Satisfies clauses w) := by
  exact RSGPaper.QuarticGraphReduction.full_iff_proved
#print axioms solution
