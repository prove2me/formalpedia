-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.dual_threshold_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:46:32.019281+00:00
-- url     : https://prove2.me/submissions/7b047855-9d78-486b-a7a5-2a49b96fc7f5

import Mathlib
import Definitions.hex_8f.hex_33.Def_BudgetedAuctionLearning_Robustness_DualPotential

section
open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal ENNReal

namespace BudgetedAuctionLearning.Robustness
namespace Dev.AtZero

lemma integrable_vO (D : Measure ValuePair) [IsProbabilityMeasure D] :
    Integrable (fun v : ValuePair => (v.2 : ℝ)) D := by
  refine Integrable.of_bound (C := 1) ?_ ?_
  · exact (continuous_subtype_val.comp continuous_snd).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      have h0 := v.2.2.1
      have h1 := v.2.2.2
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1

lemma lint_vO (D : Measure ValuePair) [IsProbabilityMeasure D] :
    ∫⁻ v, ENNReal.ofReal (v.2 : ℝ) ∂D = ENNReal.ofReal (meanOptimizerValue D) := by
  unfold meanOptimizerValue
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_vO D)
    (Filter.Eventually.of_forall fun v => v.2.2.1)]

lemma roundValue_le (b : ℝ≥0) (v : ValuePair) : roundValue b v ≤ (v.2 : ℝ) := by
  unfold roundValue
  have h0 := v.2.2.1
  split_ifs <;> simp [h0]

lemma expValue_le (D : Measure ValuePair) [IsProbabilityMeasure D] (a : FakeValue) :
    expValue D a ≤ ENNReal.ofReal (meanOptimizerValue D) := by
  rw [← lint_vO]
  exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (roundValue_le _ _)

lemma randValue_le (D : Measure ValuePair) [IsProbabilityMeasure D] (V : RandomizedFakeValue) :
    randValue D V ≤ ENNReal.ofReal (meanOptimizerValue D) := by
  rw [← lint_vO]
  refine lintegral_mono fun v => ?_
  have := V.isMarkov
  calc ∫⁻ b, ENNReal.ofReal (roundValue b v) ∂(V.kernel v.2)
      ≤ ∫⁻ b, ENNReal.ofReal (v.2 : ℝ) ∂(V.kernel v.2) :=
        lintegral_mono fun b => ENNReal.ofReal_le_ofReal (roundValue_le _ _)
    _ = ENNReal.ofReal (v.2 : ℝ) := by simp

lemma bench_le (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D] (ρL μ : ℝ) :
    lagrangianBenchmark fmt D ρL μ ≤ ((meanOptimizerValue D : ℝ) : EReal) := by
  unfold lagrangianBenchmark
  refine iSup_le fun V => iSup_le fun lam => iSup_le fun _ => ?_
  calc ((randValue D V : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * randPayO fmt D V : ℝ≥0∞) : EReal)
      ≤ ((randValue D V : ℝ≥0∞) : EReal) := by
        exact EReal.sub_le_of_le_add (le_add_of_nonneg_right (by exact_mod_cast (zero_le : (0:ℝ≥0∞) ≤ _)))
    _ ≤ ((ENNReal.ofReal (meanOptimizerValue D) : ℝ≥0∞) : EReal) := by
        exact_mod_cast randValue_le D V
    _ = ((meanOptimizerValue D : ℝ) : EReal) := by
        rw [EReal.coe_ennreal_ofReal]
        have : 0 ≤ meanOptimizerValue D := integral_nonneg fun v => v.2.2.1
        simp [this]

lemma dual_zero (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D] (ρL μ g : ℝ) :
    dualFunction fmt D ρL μ 0 g = (((meanOptimizerValue D + g * ρL : ℝ)) : EReal) := by
  have hE : 0 ≤ meanOptimizerValue D := integral_nonneg fun v => v.2.2.1
  have hc : ((ENNReal.ofReal (meanOptimizerValue D) : ℝ≥0∞) : EReal) = ((meanOptimizerValue D : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal]; simp [hE]
  unfold dualFunction
  apply le_antisymm
  · refine iSup_le fun a => ?_
    simp only [mul_zero, ENNReal.ofReal_zero, zero_mul, EReal.coe_ennreal_zero, sub_zero]
    have h1 : ((expValue D a : ℝ≥0∞) : EReal) ≤ ((meanOptimizerValue D : ℝ) : EReal) := by
      rw [← hc]; exact_mod_cast expValue_le D a
    calc ((expValue D a : ℝ≥0∞) : EReal) + ((g * ρL : ℝ) : EReal)
        ≤ ((meanOptimizerValue D : ℝ) : EReal) + ((g * ρL : ℝ) : EReal) := add_le_add h1 le_rfl
      _ = _ := by rw [← EReal.coe_add]
  · let a : FakeValue := ⟨fun _ => 2, measurable_const⟩
    refine le_trans ?_ (le_iSup _ a)
    have : expValue D a = ENNReal.ofReal (meanOptimizerValue D) := by
      rw [← lint_vO]
      unfold expValue
      refine lintegral_congr fun v => ?_
      have h1 : (v.1 : ℝ) < ((a.toFun v.2 : ℝ≥0) : ℝ) := by
        have := v.1.2.2
        show (v.1 : ℝ) < ((2 : ℝ≥0) : ℝ)
        norm_num; linarith
      have h2 : (v.1 : ℝ) < 2 := by have := v.1.2.2; linarith
      simp [roundValue, h2, a]
    simp only [mul_zero, ENNReal.ofReal_zero, zero_mul, EReal.coe_ennreal_zero, sub_zero]
    rw [this, hc, ← EReal.coe_add]

end Dev.AtZero

theorem chk_dual_threshold_at_zero (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]
    (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) :
    dualThreshold fmt D ρL μ 0 =
        -(((meanOptimizerValue D : ℝ) : EReal) - lagrangianBenchmark fmt D ρL μ) / ((ρL : ℝ) : EReal) ∧
      dualThreshold fmt D ρL μ 0 ≤ 0 := by
  have hle := Dev.AtZero.bench_le fmt D ρL μ
  have hth : dualThreshold fmt D ρL μ 0 = ⨆ (g : ℝ) (_ : g ≤ 0 ∧ (((meanOptimizerValue D + g * ρL : ℝ)) : EReal) ≤ lagrangianBenchmark fmt D ρL μ), (g : EReal) := by
    unfold dualThreshold; simp only [Dev.AtZero.dual_zero]
  generalize hR : lagrangianBenchmark fmt D ρL μ = R at hle hth ⊢
  induction R using EReal.rec with
  | bot =>
    have h0 : dualThreshold fmt D ρL μ 0 = ⊥ := by
      rw [hth]
      refine le_bot_iff.mp (iSup_le fun g => iSup_le fun h => ?_)
      exact absurd h.2 (not_le.mpr (EReal.bot_lt_coe _))
    rw [h0]
    refine ⟨?_, bot_le⟩
    have : ((meanOptimizerValue D : ℝ) : EReal) - ⊥ = ⊤ := by simp
    rw [this]
    have hρ : ((ρL : ℝ) : EReal) ≠ 0 := by exact_mod_cast hρL.ne'
    have : (⊥ : EReal) / ((ρL : ℝ) : EReal) = ⊥ := EReal.bot_div_of_pos_ne_top (by exact_mod_cast hρL) (by simp)
    rw [EReal.neg_top, this]
  | coe r =>
    have hr : r ≤ meanOptimizerValue D := by exact_mod_cast hle
    set E := meanOptimizerValue D with hEdef
    have hval : dualThreshold fmt D ρL μ 0 = (((r - E) / ρL : ℝ) : EReal) := by
      rw [hth]
      apply le_antisymm
      · refine iSup_le fun g => iSup_le fun h => ?_
        have h2 : E + g * ρL ≤ r := by exact_mod_cast h.2
        have : g ≤ (r - E) / ρL := by rw [le_div_iff₀ hρL]; linarith
        exact_mod_cast this
      · refine le_trans ?_ (le_iSup₂ ((r - E) / ρL) (⟨?_, ?_⟩ : (r - E) / ρL ≤ 0 ∧ _))
        · exact le_rfl
        · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hρL.le
        · have : E + (r - E) / ρL * ρL = r := by field_simp; ring
          rw [this]
    rw [hval]
    refine ⟨?_, ?_⟩
    · rw [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_div]
      congr 1; ring
    · exact_mod_cast div_nonpos_of_nonpos_of_nonneg (by linarith) hρL.le
  | top => exact absurd hle (by simp)
end BudgetedAuctionLearning.Robustness
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.chk_dual_threshold_at_zero := @BudgetedAuctionLearning.Robustness.chk_dual_threshold_at_zero
