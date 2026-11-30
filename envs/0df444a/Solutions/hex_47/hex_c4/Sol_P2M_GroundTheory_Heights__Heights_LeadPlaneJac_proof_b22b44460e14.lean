-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LeadPlaneJac_proof_b22b44460e14
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T05:04:37.521737+00:00
-- url     : https://prove2.me/submissions/fe279211-5ea0-4aef-a9b4-9aa1f284c4ef

import Mathlib
import Definitions.hex_6c.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsLeadPlaneJac
import Definitions.hex_48.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PLeadPlaneJac
import Theorems.hex_f4.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_det_linProj_comp_zeroExt_133519947d4f
import Theorems.hex_37.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_eq_zeroExt_of_a65a279d9723
import Theorems.hex_be.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_norm_zeroExt_611dca0a2c09
import Theorems.hex_3a.hex_38.Thm_P2M_GroundTheory_Heights__Heights_zeroExt_apply_of_le_3705d4a23042


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open Module
namespace GroundTheory.Heights₂.Heights
namespace LeadPlaneJac
theorem _root_.solution : LeadPlaneJac.Statement := by
  intro m k π
  have hmem : ∀ x, zeroExt m k x ∈ leadCoordPlane (m + k) m := fun x j hj => zeroExt_apply_of_le x j hj
  let e : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] leadCoordPlane (m + k) m := (zeroExt m k).codRestrict (leadCoordPlane (m + k) m) hmem
  let eᵢ : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] leadCoordPlane (m + k) m :=
    { toLinearMap := e, norm_map' := fun x => norm_zeroExt m k x }
  have he_surj : Function.Surjective e := by
    rintro ⟨y, hy⟩
    exact ⟨_, Subtype.ext (eq_zeroExt_of hy).symm⟩
  have hrank : finrank ℂ (EuclideanSpace ℂ (Fin m)) = finrank ℂ (leadCoordPlane (m + k) m) :=
    (LinearEquiv.ofBijective e ⟨eᵢ.injective, he_surj⟩).finrank_eq
  have hcomp : ((linProjₗ π).comp (leadCoordPlane (m + k) m).subtype).comp e = (linProjₗ π).comp (zeroExt m k) := rfl
  have he1 : LinearMap.normDet (𝕜 := ℂ) (U := EuclideanSpace ℂ (Fin m)) (V := leadCoordPlane (m + k) m) e = 1 := by
    have h := LinearIsometry.normDet_eq_one (𝕜 := ℂ) (U := EuclideanSpace ℂ (Fin m)) (V := leadCoordPlane (m + k) m) eᵢ
    exact h
  have key := LinearMap.normDet_comp_of_finrank_eq (𝕜 := ℂ) (U := EuclideanSpace ℂ (Fin m)) (V := leadCoordPlane (m + k) m)
    (W := EuclideanSpace ℂ (Fin m)) e ((linProjₗ π).comp (leadCoordPlane (m + k) m).subtype) hrank
  rw [hcomp, he1, mul_one, LinearMap.normDet_eq_norm_det, det_linProj_comp_zeroExt] at key
  unfold tangentJac
  rw [← key]
end LeadPlaneJac
end GroundTheory.Heights₂.Heights
