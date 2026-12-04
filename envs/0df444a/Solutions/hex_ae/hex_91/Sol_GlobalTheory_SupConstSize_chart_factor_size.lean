-- Prove2me | solution 1 for GlobalTheory.SupConstSize.chart_factor_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:53.966368+00:00
-- url     : https://prove2.me/submissions/ead73204-0d41-4693-81a7-bd1cba4cc7bb

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_b8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSizeBoundsClassNumberVolume
import Definitions.hex_b6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogClassNumberLeLogAbsDiscrDiv
import Definitions.hex_fe.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupremumConstantLogBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SupConstSize
open Real
open NumberField MeasureTheory
open scoped ENNReal
open Real
namespace GlobalTheory.SupConstSize
namespace _root_.GlobalTheory.SupConstSize
theorem _root_.solution (E : Type) [Field E] [NumberField E] (r : ℕ) (w L : ℝ)
    (hf : 1 ≤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E : ℝ)) (hr : 2 ≤ r) (hw : 1 ≤ w) (hL : 1 ≤ L)
    (hfr : Real.log (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E) + Real.log r ≤ L) (hlw : Real.log w ≤ 2 * L) :
    1 ≤ 8 * ((_root_.GlobalTheory.LevGeo.dimFl E r).factorial : ℝ) /
        (Real.pi * _root_.GlobalTheory.LevGeo.chartRad E r w ^ 2) ^ _root_.GlobalTheory.LevGeo.dimFl E r ∧
    Real.log (8 * ((_root_.GlobalTheory.LevGeo.dimFl E r).factorial : ℝ) /
        (Real.pi * _root_.GlobalTheory.LevGeo.chartRad E r w ^ 2) ^ _root_.GlobalTheory.LevGeo.dimFl E r) ≤
      3 * Real.log 2 + (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E : ℝ) * (r : ℝ) ^ 2 / 2 * (12 * L + 16 * Real.log 2) := by
  have hfN : 1 ≤ _root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E := by exact_mod_cast hf
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ : _root_.GlobalTheory.LevGeo.chartRad E r w = 1 / (200 * (r : ℝ) ^ 3 * (w + _root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E)) := by
    unfold _root_.GlobalTheory.LevGeo.chartRad
    rfl
  have hnN : _root_.GlobalTheory.LevGeo.dimFl E r = _root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E * (r * (r - 1) / 2) := by
    unfold _root_.GlobalTheory.LevGeo.dimFl
    rfl
  have hn1 : 1 ≤ _root_.GlobalTheory.LevGeo.dimFl E r := by
    rw [hnN]
    have h2 : 2 * 1 ≤ r * (r - 1) := Nat.mul_le_mul hr (by omega)
    have h3 : 1 ≤ r * (r - 1) / 2 := (Nat.le_div_iff_mul_le two_pos).2 (by omega)
    exact one_le_mul_of_one_le_of_one_le hfN h3
  have hnle : (_root_.GlobalTheory.LevGeo.dimFl E r : ℝ) ≤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E : ℝ) * (r : ℝ) ^ 2 / 2 := by
    rw [hnN, Nat.cast_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Nat.cast_div_le.trans ?_
    have : ((r * (r - 1) : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul_left r (Nat.sub_le r 1)
    push_cast at this ⊢
    linarith
  generalize _root_.GlobalTheory.LevGeo.dimFl E r = n at hn1 hnle ⊢
  rw [hρ]
  set f : ℝ := (_root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E : ℝ) with hfdef
  have hf0 : 0 < f := by linarith
  have hr0 : 0 < (r : ℝ) := by linarith
  have hw0 : 0 < w := by linarith
  set u : ℝ := 200 * (r : ℝ) ^ 3 * (w + f) with hu
  have hu4 : 4 ≤ u := by
    have : 1 ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have : 2 ≤ w + f := by linarith
    nlinarith
  have hu0 : 0 < u := by linarith
  have hq : Real.pi * (1 / u) ^ 2 = Real.pi / u ^ 2 := by
    rw [div_pow, one_pow, mul_one_div]
  rw [hq]
  have hqpos : 0 < Real.pi / u ^ 2 := div_pos Real.pi_pos (by positivity)
  have hq1 : Real.pi / u ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_lt_four]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (pow_pos hqpos n), one_mul]
    calc (Real.pi / u ^ 2) ^ n ≤ 1 := pow_le_one₀ hqpos.le hq1
      _ ≤ 8 * (n.factorial : ℝ) := by linarith
  · have hY : 8 * (n.factorial : ℝ) / (Real.pi / u ^ 2) ^ n ≤ 8 * ((n : ℝ) / (Real.pi / u ^ 2)) ^ n := by
      rw [div_pow (n : ℝ) (Real.pi / u ^ 2) n, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
      exact_mod_cast Nat.factorial_le_pow n
    have hwf : w + f ≤ 2 * w * f := by nlinarith [mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 hf)]
    have hratio : (n : ℝ) / (Real.pi / u ^ 2) ≤ 2 ^ 16 * (f * r) ^ 8 * w ^ 2 := by
      rw [div_div_eq_mul_div, div_le_iff₀ Real.pi_pos]
      have hule : u ≤ 200 * (r : ℝ) ^ 3 * (2 * w * f) := mul_le_mul_of_nonneg_left hwf (by positivity)
      have h1 : (n : ℝ) * u ^ 2 ≤ f * (r : ℝ) ^ 2 / 2 * (200 * (r : ℝ) ^ 3 * (2 * w * f)) ^ 2 :=
        mul_le_mul hnle (pow_le_pow_left₀ hu0.le hule 2) (by positivity) (by positivity)
      have h38 : f ^ 3 ≤ f ^ 8 := pow_le_pow_right₀ hf (by norm_num)
      have h2 : 80000 * f ^ 3 ≤ 2 ^ 16 * Real.pi * f ^ 8 := by
        have : (80000 : ℝ) ≤ 2 ^ 16 * Real.pi := by nlinarith [Real.pi_gt_three]
        nlinarith [pow_pos hf0 8]
      calc (n : ℝ) * u ^ 2 ≤ f * (r : ℝ) ^ 2 / 2 * (200 * (r : ℝ) ^ 3 * (2 * w * f)) ^ 2 := h1
        _ = ((r : ℝ) ^ 8 * w ^ 2) * (80000 * f ^ 3) := by ring
        _ ≤ ((r : ℝ) ^ 8 * w ^ 2) * (2 ^ 16 * Real.pi * f ^ 8) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 ^ 16 * (f * r) ^ 8 * w ^ 2 * Real.pi := by ring
    have hratio0 : 0 < (n : ℝ) / (Real.pi / u ^ 2) := div_pos (by linarith) hqpos
    have hlog : Real.log ((n : ℝ) / (Real.pi / u ^ 2)) ≤ 12 * L + 16 * Real.log 2 := by
      refine (Real.log_le_log hratio0 hratio).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_mul hf0.ne' hr0.ne']
      push_cast
      linarith
    have hC : 0 ≤ 12 * L + 16 * Real.log 2 := by
      have := Real.log_pos one_lt_two
      linarith
    calc Real.log (8 * (n.factorial : ℝ) / (Real.pi / u ^ 2) ^ n)
        ≤ Real.log (8 * ((n : ℝ) / (Real.pi / u ^ 2)) ^ n) := Real.log_le_log (by positivity) hY
      _ = 3 * Real.log 2 + n * Real.log ((n : ℝ) / (Real.pi / u ^ 2)) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
            show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Real.log 2 + n * (12 * L + 16 * Real.log 2) := by
          gcongr
      _ ≤ 3 * Real.log 2 + f * (r : ℝ) ^ 2 / 2 * (12 * L + 16 * Real.log 2) := by
          gcongr
end _root_.GlobalTheory.SupConstSize
end GlobalTheory.SupConstSize
