-- Prove2me | solution 1 for GlobalTheory.T.inv_upperUnitriangular_superdiag_neg
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:25:22.626717+00:00
-- url     : https://prove2.me/submissions/7a9d83d1-c311-4969-80e2-c56c5439a772

import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUpperUnitriangularSuperdiagNeg
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUpperUnitriangularSuperdiagNegStatement
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (k : Type) [Field k] (n : ℕ) (A : Matrix (Fin n) (Fin n) k), (∀ x y : Fin n, y < x → A x y = 0) → (∀ x, A x x = 1) → (∀ x y : Fin n, y < x → A⁻¹ x y = 0) ∧ (∀ x, A⁻¹ x x = 1) ∧ ∀ x y : Fin n, x.1 + 1 = y.1 → A⁻¹ x y = - A x y  := by
  intro k _ n A hA hd
  have hTri : A.BlockTriangular id := fun i j h => hA i j h
  have hdet : A.det = 1 := by rw [Matrix.det_of_upperTriangular hTri]; simp [hd]
  have hunit : IsUnit A.det := by rw [hdet]; exact isUnit_one
  haveI : Invertible A := Matrix.invertibleOfIsUnitDet A hunit
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hup : A⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hTri
  have hup' : ∀ x y : Fin n, y < x → A⁻¹ x y = 0 := fun x y h => hup h
  have hdiag : ∀ x : Fin n, A⁻¹ x x = 1 := by
    intro x
    have h := congrFun (congrFun hmul x) x
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single x] at h
    · simpa [hd x] using h
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with hlt | hgt
      · rw [hA x b hlt, zero_mul]
      · rw [hup' b x hgt, mul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  refine ⟨hup', hdiag, ?_⟩
  intro x y hxy
  have hne : x ≠ y := by
    intro h; subst h; omega
  have h := congrFun (congrFun hmul x) y
  rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at h
  have hsub : ∑ k, A x k * A⁻¹ k y = ∑ k ∈ ({x, y} : Finset (Fin n)), A x k * A⁻¹ k y := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases lt_or_gt_of_ne hk.1 with h1 | h1
    · rw [hA x k h1, zero_mul]
    · rcases lt_or_gt_of_ne hk.2 with h2 | h2
      · exfalso
        have a1 := Fin.lt_def.1 h1
        have a2 := Fin.lt_def.1 h2
        omega
      · rw [hup' k y h2, mul_zero]
  rw [hsub, Finset.sum_pair hne, hd x, hdiag y] at h
  linear_combination h

