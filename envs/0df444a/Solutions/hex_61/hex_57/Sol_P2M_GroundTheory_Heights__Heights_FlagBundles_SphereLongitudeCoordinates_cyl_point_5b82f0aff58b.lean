-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cyl_point_5b82f0aff58b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:15:34.584669+00:00
-- url     : https://prove2.me/submissions/9d4cb828-74d5-4882-a6f7-3a4ee1228561

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Theorems.hex_96.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_norm_vector_three_eq_sqrt_ae4ca58e0a4a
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
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) (φ z : ℝ) :
    ‖(!₂[ρ * Real.cos φ, ρ * Real.sin φ, z] : E3)‖ = Real.sqrt (ρ ^ 2 + z ^ 2) ∧
    (Real.sqrt (ρ ^ 2 + z ^ 2))⁻¹ • (!₂[ρ * Real.cos φ, ρ * Real.sin φ, z] : E3) =
      spherePoint (z / Real.sqrt (ρ ^ 2 + z ^ 2)) φ := by
  have hn : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 + z ^ 2 = ρ ^ 2 + z ^ 2 := by
    have := Real.cos_sq_add_sin_sq φ
    linear_combination ρ ^ 2 * this
  refine ⟨by rw [SphereLongitudeCoordinates.norm_vector_three_eq_sqrt, hn], ?_⟩
  set r := Real.sqrt (ρ ^ 2 + z ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = ρ ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt (1 - (z / r) ^ 2) = ρ / r := by
    rw [show 1 - (z / r) ^ 2 = (ρ / r) ^ 2 by field_simp; linarith]
    exact Real.sqrt_sq (div_pos hρ hr0).le
  ext i
  fin_cases i <;> simp [spherePoint, hs] <;> field_simp
end SphereLongitudeCoordinates
end GroundTheory.Heights₂.Heights.FlagBundles
