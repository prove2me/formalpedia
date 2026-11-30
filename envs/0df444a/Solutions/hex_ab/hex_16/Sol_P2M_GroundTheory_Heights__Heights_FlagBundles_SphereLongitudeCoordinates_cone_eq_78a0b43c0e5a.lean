-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cone_eq_78a0b43c0e5a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:16:30.093731+00:00
-- url     : https://prove2.me/submissions/2e45f218-e24e-4f37-be4b-290c7f08924a

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SphereLongitudeCoordinates
theorem _root_.solution (s : Set E3) :
    Ioo (0 : ℝ) 1 • ((↑) '' ((↑) ⁻¹' s : Set Sphere2) : Set E3) =
      {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ s} := by
  ext x
  constructor
  · rintro ⟨a, ha, _, ⟨n, hn, rfl⟩, rfl⟩
    have h1 : ‖(n : E3)‖ = 1 := by simp
    have hna : ‖a • (n : E3)‖ = a := by rw [norm_smul, h1, mul_one, Real.norm_of_nonneg ha.1.le]
    refine ⟨by rw [hna]; exact ha.1, by rw [hna]; exact ha.2, ?_⟩
    rw [hna, smul_smul, inv_mul_cancel₀ ha.1.ne', one_smul]
    exact hn
  · rintro ⟨h0, h1, h2⟩
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    exact ⟨‖x‖, ⟨h0, h1⟩, ‖x‖⁻¹ • x, ⟨⟨_, hu⟩, h2, rfl⟩, smul_inv_smul₀ h0.ne' x⟩
end SphereLongitudeCoordinates
end GroundTheory.Heights₂.Heights.FlagBundles
