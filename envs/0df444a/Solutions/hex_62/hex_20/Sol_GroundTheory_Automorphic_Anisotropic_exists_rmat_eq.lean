-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.exists_rmat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T23:54:28.151123+00:00
-- url     : https://prove2.me/submissions/ee8523b2-42c0-4633-b26c-1b3f9b839aed

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Theorems.hex_e8.hex_bb.Thm_GroundTheory_Automorphic_Anisotropic_coords_mul_left
import Theorems.hex_19.hex_75.Thm_GroundTheory_Automorphic_Anisotropic_rmatHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Anisotropic.rmatHom_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Matrix TensorProduct
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {A : Type*} [Ring A] [Algebra K A] (b : Module.Basis κ K A)
variable (R : Type*) [CommRing R] [Algebra K R]
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (g : Matrix κ κ R)
    (hg : ∀ j, lmat b R (baseBasis b R j) * g = g * lmat b R (baseBasis b R j)) :
    ∃ x, rmat b R x = g := by
  let φ : R ⊗[K] A →ₗ[R] R ⊗[K] A :=
    (coords b R).symm.toLinearMap ∘ₗ g.vecMulLinear ∘ₗ (coords b R).toLinearMap
  have hφ : ∀ z, coords b R (φ z) = coords b R z ᵥ* g := by
    intro z
    simp [φ]
  have hj : ∀ j z, φ (baseBasis b R j * z) = baseBasis b R j * φ z := by
    intro j z
    apply (coords b R).injective
    rw [hφ, coords_mul_left, coords_mul_left, hφ, vecMul_vecMul, vecMul_vecMul, hg]
  have ha : ∀ a z, φ (a * z) = a * φ z := by
    intro a z
    rw [eq_sum_coords b R a, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, hj]
  refine ⟨φ 1, ?_⟩
  ext k l
  have h1 : baseBasis b R k * φ 1 = φ (baseBasis b R k) := by rw [← ha, mul_one]
  simp only [rmat, h1, hφ, coords_baseBasis, single_one_vecMul, Matrix.row_apply]
end GroundTheory.Automorphic.Anisotropic
