-- Prove2me | solution 1 for GlobalTheory.final_pointwise_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:39.573871+00:00
-- url     : https://prove2.me/submissions/1e5d3cdc-46fb-43b0-8357-5be1d04d1ad8

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_e5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHolomorphicExtensionNearZerosStatement
import Definitions.hex_64.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothCutoffSlopeThreeQuartersStatement
import Definitions.hex_19.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableNsqExtendAndPsiStatement
import Definitions.hex_db.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedEstimateEtalePartManifoldStatement
import Definitions.hex_80.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionAcrossHypersurfaceValuesAtZerosStatement
import Definitions.hex_0a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSublevelTailLeOfFiniteStatement
import Definitions.hex_bc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureComplNonvanishingSetEqZeroOfDenseStatement
import Definitions.hex_85.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ExtensionEtaleCoordinatesFiniteZeros
import Theorems.hex_00.hex_c9.Thm_GlobalTheory_norm_sub_sq_le_of_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (n : ℕ) (x T tv ep e : ℝ) (Fp hp : ℂ) (hep : 0 ≤ ep) (he : 0 ≤ e) :
    2 ^ n * (1 / (1 + x ^ 2) * (‖Fp‖ ^ 2 * ep) * e) ≤
      2 ^ n * (32 / 31 * ((‖(tv : ℂ) * hp - Fp‖ ^ 2 * ep) * (wT T x * e)) +
        32 * (tv ^ 2 * (1 / (1 + x ^ 2) * (‖hp‖ ^ 2 * ep) * e))) := by
  have hnorm := norm_sub_sq_le_of_split ((tv : ℂ) * hp) ((tv : ℂ) * hp - Fp)
  rw [sub_sub_cancel] at hnorm
  have hu : ‖(tv : ℂ) * hp‖ ^ 2 = tv ^ 2 * ‖hp‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hu] at hnorm
  have hγ0 : 0 ≤ 1 / (1 + x ^ 2) := by positivity
  have hmin : 0 < 1 + min (x ^ 2) ((T + 1) ^ 2) :=
    lt_of_lt_of_le one_pos (le_add_of_nonneg_right (le_min (sq_nonneg _) (sq_nonneg _)))
  have hγw : 1 / (1 + x ^ 2) ≤ wT T x := by
    unfold wT
    exact one_div_le_one_div_of_le hmin (by linarith [min_le_left (x ^ 2) ((T + 1) ^ 2)])
  have hv0 : 0 ≤ ‖(tv : ℂ) * hp - Fp‖ ^ 2 := sq_nonneg _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)
  have h1 : 1 / (1 + x ^ 2) * (‖Fp‖ ^ 2 * ep) * e ≤
      1 / (1 + x ^ 2) * e * ep * (32 / 31 * ‖(tv : ℂ) * hp - Fp‖ ^ 2 + 32 * (tv ^ 2 * ‖hp‖ ^ 2)) := by
    calc 1 / (1 + x ^ 2) * (‖Fp‖ ^ 2 * ep) * e = 1 / (1 + x ^ 2) * e * ep * ‖Fp‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)
  have h2 : 1 / (1 + x ^ 2) * (32 / 31 * ‖(tv : ℂ) * hp - Fp‖ ^ 2 * ep * e) ≤
      wT T x * (32 / 31 * ‖(tv : ℂ) * hp - Fp‖ ^ 2 * ep * e) :=
    mul_le_mul_of_nonneg_right hγw (by positivity)
  nlinarith [h1, h2]
end GlobalTheory
