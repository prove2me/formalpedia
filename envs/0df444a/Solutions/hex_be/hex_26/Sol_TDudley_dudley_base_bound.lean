-- Prove2me | solution 1 for TDudley.dudley_base_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:20.603842+00:00
-- url     : https://prove2.me/submissions/12c8b593-fee7-40aa-920c-fa38db6fc0d1

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_e0.hex_4e.Thm_TDudley_sub_gaussian_max_diff_bound
import Theorems.hex_4b.hex_cb.Thm_TDudley_IsSubGaussian_mono
import Theorems.hex_34.hex_fc.Thm_TDudley_sup_abs_diff_eq_sup_diff_finite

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
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {T : Set α}
  {X : Ω → α → ℝ}
  {D : ℝ} (hD : 0 ≤ D)
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) μ)
  (U : Set α) (hU_subset : U ⊆ T) (hU_finite : U.Finite) (hU_nonempty : U.Nonempty)
  (hU_card : U.ncard ≤ subsetENetCard T (D / 2))
  (h_diam : ∀ u ∈ U, ∀ v ∈ U, dist u v ≤ D)
  :
  ∫ ω, (⨆ u ∈ U, ⨆ v ∈ U, |X ω u - X ω v|) ∂μ ≤ 2 * D * Real.sqrt (Real.log (subsetENetCard T (D / 2))) := by
    by_contra h_contra;
    
    have h_sub_gaussian_max_diff_bound : ∫ ω, (⨆ u ∈ U, ⨆ v ∈ U, X ω u - X ω v) ∂μ ≤ Real.sqrt (2 * D^2 * Real.log (U.ncard^2)) := by
      convert sub_gaussian_max_diff_bound hU_finite hU_nonempty _ _ using 1;
      · exact borel α;
      · infer_instance;
      · positivity;
      · exact fun u hu v hv => IsSubGaussian_mono ( h_sg u ( hU_subset hu ) v ( hU_subset hv ) ) ( pow_le_pow_left₀ ( dist_nonneg ) ( h_diam u hu v hv ) 2 );
    refine' h_contra ( le_trans _ ( h_sub_gaussian_max_diff_bound.trans _ ) );
    · 
      have h_abs_eq_sup : ∀ ω, (⨆ u ∈ U, ⨆ v ∈ U, |X ω u - X ω v|) = (⨆ u ∈ U, ⨆ v ∈ U, X ω u - X ω v) := by
        exact fun ω => sup_abs_diff_eq_sup_diff_finite U hU_finite hU_nonempty;
      simp +decide only [h_abs_eq_sup];
      rfl;
    · rw [ Real.sqrt_le_iff ];
      norm_num [ mul_pow ];
      have hU_ncard_pos : 0 < U.ncard := (Set.ncard_pos (hs := hU_finite)).2 hU_nonempty
      have hCover_ncard_pos : 0 < subsetENetCard T (D / 2) := lt_of_lt_of_le hU_ncard_pos hU_card
      have hCover_one_le : 1 ≤ subsetENetCard T (D / 2) := Nat.succ_le_of_lt hCover_ncard_pos
      exact ⟨
        by positivity,
        by
          rw [Real.sq_sqrt (Real.log_nonneg (mod_cast hCover_one_le))]
          nlinarith [Real.log_le_log (Nat.cast_pos.mpr hU_ncard_pos) (Nat.cast_le.mpr hU_card)] ⟩
end TDudley
