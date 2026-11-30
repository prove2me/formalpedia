-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_7f636574f698
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:15:41.654529+00:00
-- url     : https://prove2.me/submissions/676ffa43-be48-4c40-860e-c6ac50ef220d

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Theorems.hex_cb.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_height_subst_010ee3253d26
import Theorems.hex_17.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_pow_c890fa03a3d7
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
theorem _root_.solution (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
        ∫⁻ z, (if ρ ^ 2 + z ^ 2 < 1 then g (z / Real.sqrt (ρ ^ 2 + z ^ 2)) else 0) =
      3⁻¹ * ∫⁻ c in Ioo (-1 : ℝ) 1, g c := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
      (ENNReal.ofReal (p.1 / Real.sqrt (1 - p.2 ^ 2) ^ 3) *
        (if p.1 ^ 2 < 1 - p.2 ^ 2 then g p.2 else 0))) := by
    refine (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul
      ((by fun_prop : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.1 / Real.sqrt (1 - p.2 ^ 2) ^ 3)).mul
      (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (hg.comp measurable_snd)
        measurable_const))
  calc _ = ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal ρ *
          (ENNReal.ofReal (ρ / Real.sqrt (1 - c ^ 2) ^ 3) *
            (if ρ ^ 2 < 1 - c ^ 2 then g c else 0)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
        rw [SphereLongitudeCoordinates.height_subst hρ,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ c in Ioo (-1 : ℝ) 1, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
          (ENNReal.ofReal (ρ / Real.sqrt (1 - c ^ 2) ^ 3) *
            (if ρ ^ 2 < 1 - c ^ 2 then g c else 0)) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ c in Ioo (-1 : ℝ) 1, 3⁻¹ * g c := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
        have hpos : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
        set w := Real.sqrt (1 - c ^ 2) with hwdef
        have hw : 0 < w := Real.sqrt_pos.2 hpos
        calc _ = ∫⁻ ρ in Ioi (0 : ℝ),
              (Iio w).indicator (fun ρ => ENNReal.ofReal (ρ ^ 2 / w ^ 3)) ρ * g c := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
              have e : ρ ^ 2 < 1 - c ^ 2 ↔ ρ ∈ Iio w := by
                rw [mem_Iio, hwdef, Real.lt_sqrt (le_of_lt hρ)]
              by_cases h : ρ ^ 2 < 1 - c ^ 2
              · rw [if_pos h, indicator_of_mem (e.1 h), ← mul_assoc,
                  ← ENNReal.ofReal_mul (le_of_lt hρ)]
                congr 2
                ring
              · rw [if_neg h, indicator_of_notMem (fun h' => h (e.2 h'))]
                simp
          _ = (∫⁻ ρ in Ioi (0 : ℝ),
              (Iio w).indicator (fun ρ => ENNReal.ofReal (ρ ^ 2 / w ^ 3)) ρ) * g c :=
              lintegral_mul_const _ ((by fun_prop : Measurable fun ρ : ℝ =>
                ENNReal.ofReal (ρ ^ 2 / w ^ 3)).indicator measurableSet_Iio)
          _ = 3⁻¹ * g c := by
              rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,
                SphereLongitudeCoordinates.radial_pow hw]
    _ = 3⁻¹ * ∫⁻ c in Ioo (-1 : ℝ) 1, g c := lintegral_const_mul _ hg
end SphereLongitudeCoordinates
end GroundTheory.Heights₂.Heights.FlagBundles
