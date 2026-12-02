-- Prove2me | solution 2 for GlobalTheory.ConcaveTwist.twEta_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:07:35.876551+00:00
-- url     : https://prove2.me/submissions/b194061b-accd-4faf-9896-fa9d7bc4b97c

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities
import Theorems.hex_e9.hex_f9.Thm_GlobalTheory_ConcaveTwist_logistic_pos
import Theorems.hex_f9.hex_07.Thm_GlobalTheory_ConcaveTwist_logistic_lt_one
import Theorems.hex_6e.hex_63.Thm_GlobalTheory_ConcaveTwist_twV_nonneg
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_ConcaveTwist_twV_le
import Theorems.hex_cd.hex_79.Thm_GlobalTheory_ConcaveTwist_twV_le_self
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open GlobalTheory GlobalTheory.ConcaveTwist
namespace GlobalTheory.ConcaveTwist
theorem _root_.solution (T y : ℝ) (hT : 0 ≤ T) (hy : 0 ≤ y) :
    0 ≤ twEta1 T y ∧ twEta1 T y ≤ 2 ∧ 2 ≤ twEta T y ∧ twEta2 T y < 0 ∧
      twEta T y ≤ 2 + 2 * min y (T + 1) ∧
      twEta T y + twEta1 T y ^ 2 / (-twEta2 T y) ≤ 8 * (1 + (min y (T + 1)) ^ 2) := by
  have hv0 := twV_nonneg T y hy
  have hvm : twV T y ≤ min y (T + 1) := le_min (twV_le_self T y hy) (twV_le T y hT)
  have hp0 := logistic_pos T y
  have hp1 := logistic_lt_one T y
  set v := twV T y with hvdef
  set p := twP T y with hpdef
  set m := min y (T + 1) with hmdef
  have hw : 0 < 1 + v := by linarith
  set r := (1 + v)⁻¹ with hrdef
  have hr0 : 0 < r := inv_pos.mpr hw
  have hwr : (1 + v) * r = 1 := mul_inv_cancel₀ hw.ne'
  have hr1 : r ≤ 1 := by nlinarith
  have hr2 : ((1 + v) ^ 2)⁻¹ = r ^ 2 := by rw [inv_pow]
  have hη1 : twEta1 T y = p * (1 + r) := rfl
  have hη2 : -twEta2 T y = p * (1 - p) * (1 + r) + p ^ 2 * r ^ 2 := by
    unfold twEta2; rw [← hvdef, ← hpdef, hr2]; ring
  have hη : twEta T y = 2 + v + Real.log (1 + v) := rfl
  have hlog0 : 0 ≤ Real.log (1 + v) := Real.log_nonneg (by linarith)
  have hlogv : Real.log (1 + v) ≤ v := by
    have := Real.log_le_sub_one_of_pos hw; linarith
  have hneg : 0 < -twEta2 T y := by
    rw [hη2]; have := mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (by linarith : (0:ℝ) < 1 + r)
    positivity
  have key : (2 + v) * r = 1 + r := by linear_combination hwr
  have key2 : ((2 + v) * r) ^ 2 = (1 + r) ^ 2 := by rw [key]
  have hratio : twEta1 T y ^ 2 / (-twEta2 T y) ≤ (2 + v) ^ 2 := by
    rw [div_le_iff₀ hneg]
    have e : (2 + v) ^ 2 * (-twEta2 T y) - twEta1 T y ^ 2 = (2 + v) ^ 2 * (p * (1 - p) * (1 + r)) := by
      rw [hη2, hη1]; linear_combination p ^ 2 * key2
    have : 0 ≤ (2 + v) ^ 2 * (p * (1 - p) * (1 + r)) := by
      have := sub_pos.mpr hp1; positivity
    linarith
  have hvm2 : v ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hv0 hvm 2
  refine ⟨by rw [hη1]; positivity, by rw [hη1]; nlinarith, by rw [hη]; linarith, by linarith,
    by rw [hη]; linarith, ?_⟩
  rw [hη]
  nlinarith [sq_nonneg (v - 3/7)]
end GlobalTheory.ConcaveTwist
