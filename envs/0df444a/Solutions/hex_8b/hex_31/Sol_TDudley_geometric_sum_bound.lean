-- Prove2me | solution 1 for TDudley.geometric_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:29.880177+00:00
-- url     : https://prove2.me/submissions/e67bad26-20e7-4a76-9b68-4935e1bce954

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_b4.hex_5d.Thm_IsSubGaussianProcess_mono


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {f : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
  (hf : AntitoneOn f (Set.Icc 0 D))
  (L : ℕ) :
  ∑ k ∈ Finset.range L, (D * 2 ^ (-(k : ℤ)) - D * 2 ^ (-(k + 1 : ℤ))) * f (D * 2 ^ (-(k + 1 : ℤ))) ≤
  2 * ∫ x in (D * 2 ^ (-(L + 1 : ℤ)))..(D * 2 ^ (-1 : ℤ)), f x := by
  induction' L with L ih <;> norm_num [ Finset.sum_range_succ, zpow_add₀, zpow_sub₀ ] at *;
  
  have h_split : ∫ x in (D * (1 / 2 * (1 / 2 * (2 ^ L)⁻¹)))..D * (1 / 2), f x = (∫ x in (D * (1 / 2 * (1 / 2 * (2 ^ L)⁻¹)))..D * (1 / 2 * (2 ^ L)⁻¹), f x) + (∫ x in (D * (1 / 2 * (2 ^ L)⁻¹))..D * (1 / 2), f x) := by
    rw [ intervalIntegral.integral_add_adjacent_intervals ] <;> apply_rules [ MeasureTheory.IntegrableOn.intervalIntegrable ];
    · rw [ Set.uIcc_of_le ( by nlinarith [ show ( 0 : ℝ ) ≤ D * ( 1 / 2 * ( 2 ^ L ) ⁻¹ ) by positivity ] ) ];
      exact ( hf.mono ( Set.Icc_subset_Icc ( by positivity ) ( by nlinarith [ show ( 0 : ℝ ) ≤ D * ( 1 / 2 * ( 2 ^ L ) ⁻¹ ) by positivity, inv_le_one_of_one_le₀ ( show ( 1 : ℝ ) ≤ 2 ^ L by exact one_le_pow₀ ( by norm_num ) ) ] ) ) ) |> fun h => h.integrableOn_isCompact ( CompactIccSpace.isCompact_Icc );
    · field_simp;
      exact ( hf.integrableOn_isCompact ( CompactIccSpace.isCompact_Icc ) ) |> fun h => h.mono_set ( by rw [ Set.uIcc_of_le ( by gcongr ; norm_cast ; linarith [ Nat.one_le_pow L 2 zero_lt_two ] ) ] ; exact Set.Icc_subset_Icc ( by positivity ) ( by linarith [ show D / 2 ≤ D by linarith ] ) );
  
  have h_integral_bound : ∫ x in (D * (1 / 2 * (1 / 2 * (2 ^ L)⁻¹)))..D * (1 / 2 * (2 ^ L)⁻¹), f x ≥ (D * (1 / 2 * (2 ^ L)⁻¹) - D * (1 / 2 * (1 / 2 * (2 ^ L)⁻¹))) * f (D * (1 / 2 * (2 ^ L)⁻¹)) := by
    have h_integral_bound : ∀ x ∈ Set.Icc (D * (1 / 2 * (1 / 2 * (2 ^ L)⁻¹))) (D * (1 / 2 * (2 ^ L)⁻¹)), f x ≥ f (D * (1 / 2 * (2 ^ L)⁻¹)) := by
      intro x hx; exact hf ⟨ by nlinarith [ hx.1, show ( 0 : ℝ ) ≤ D * ( 1 / 2 * ( 1 / 2 * ( 2 ^ L ) ⁻¹ ) ) by positivity ], by nlinarith [ hx.2, show ( 0 : ℝ ) ≤ D * ( 1 / 2 * ( 2 ^ L ) ⁻¹ ) by positivity, show ( 2 ^ L : ℝ ) ⁻¹ ≤ 1 by exact inv_le_one_of_one_le₀ <| one_le_pow₀ <| by norm_num ] ⟩ ⟨ by nlinarith [ hx.1, show ( 0 : ℝ ) ≤ D * ( 1 / 2 * ( 1 / 2 * ( 2 ^ L ) ⁻¹ ) ) by positivity ], by nlinarith [ hx.2, show ( 0 : ℝ ) ≤ D * ( 1 / 2 * ( 2 ^ L ) ⁻¹ ) by positivity, show ( 2 ^ L : ℝ ) ⁻¹ ≤ 1 by exact inv_le_one_of_one_le₀ <| one_le_pow₀ <| by norm_num ] ⟩ hx.2;
    refine' le_trans _ ( intervalIntegral.integral_mono_on _ _ _ h_integral_bound ) <;> norm_num;
    · exact mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( mul_le_of_le_one_left ( by positivity ) ( by norm_num ) ) ( by positivity ) ) hD.le;
    · apply_rules [ MeasureTheory.IntegrableOn.intervalIntegrable ];
      rw [ Set.uIcc_of_le ( by nlinarith [ show ( 0 : ℝ ) < D * ( 2 ^ L ) ⁻¹ by positivity ] ) ];
      exact ( hf.mono ( Set.Icc_subset_Icc ( by positivity ) ( by nlinarith [ show ( 2 ^ L : ℝ ) ⁻¹ ≤ 1 by exact inv_le_one_of_one_le₀ ( one_le_pow₀ ( by norm_num ) ) ] ) ) ) |> fun h => h.integrableOn_isCompact ( CompactIccSpace.isCompact_Icc );
  linarith [ inv_pos.mpr ( pow_pos ( zero_lt_two' ℝ ) L ), mul_inv_cancel₀ ( ne_of_gt ( pow_pos ( zero_lt_two' ℝ ) L ) ), pow_pos ( zero_lt_two' ℝ ) L ]
end TDudley
