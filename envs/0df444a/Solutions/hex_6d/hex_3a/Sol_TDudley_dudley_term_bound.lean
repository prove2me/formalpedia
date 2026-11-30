-- Prove2me | solution 1 for TDudley.dudley_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:43.404481+00:00
-- url     : https://prove2.me/submissions/35d6320f-9bcc-42a1-a882-a6d5faa0e9b4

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
  {f : ℝ → ℝ}
  {D : ℝ} (hD : 0 < D)
  (hf_antitone : AntitoneOn f (Set.Icc 0 D))
  (k : ℕ) :
  4 * (D * 2 ^ (-(k + 1 : ℝ))) * f (D * 2 ^ (-(k + 2 : ℝ))) ≤
  16 * ∫ x in Set.Icc (D * 2 ^ (-(k + 3 : ℝ))) (D * 2 ^ (-(k + 2 : ℝ))), f x := by
    
    have h_int_le : ∫ x in (Set.Icc (D * 2 ^ (-(k + 3 : ℝ))) (D * 2 ^ (-(k + 2 : ℝ)))), f x ≥ ∫ x in (Set.Icc (D * 2 ^ (-(k + 3 : ℝ))) (D * 2 ^ (-(k + 2 : ℝ)))), f (D * 2 ^ (-(k + 2 : ℝ))) := by
      refine' MeasureTheory.setIntegral_mono_on _ _ _ _ <;> norm_num;
      · refine' ( hf_antitone.mono _ ) |> fun h => h.integrableOn_isCompact ( CompactIccSpace.isCompact_Icc ) |> fun h => h.mono_set ( Set.Icc_subset_Icc _ _ );
        exact fun ⦃a⦄ a => a;
        · positivity;
        · exact mul_le_of_le_one_right hD.le ( by rw [ Real.rpow_le_one_iff_of_pos ] <;> norm_num ; linarith );
      · intro x hx₁ hx₂; apply_rules [ hf_antitone ] ; ring_nf at *; norm_num at *;
        · exact ⟨ le_trans ( by positivity ) hx₁, le_trans hx₂ ( mul_le_of_le_one_right ( by positivity ) ( by rw [ Real.rpow_le_one_iff_of_pos ] <;> norm_num ; linarith ) ) ⟩;
        · exact ⟨ by positivity, by exact mul_le_of_le_one_right hD.le ( by rw [ Real.rpow_le_one_iff_of_pos ] <;> norm_num ; linarith ) ⟩;
    norm_num [ Real.rpow_add, Real.rpow_neg ] at *;
    rw [ max_eq_left ] at h_int_le <;> nlinarith [ show 0 < D * ( 1 / 2 * ( 2 ^ k : ℝ ) ⁻¹ ) by positivity, show 0 < D * ( 1 / 8 * ( 2 ^ k : ℝ ) ⁻¹ ) by positivity, inv_pos.mpr ( show 0 < ( 2 ^ k : ℝ ) by positivity ) ]
end TDudley
