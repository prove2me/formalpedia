-- Prove2me | solution 1 for TDudley.mgf_max_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:48.248581+00:00
-- url     : https://prove2.me/submissions/3d2545de-5457-42fc-882c-7122aa6472ba

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_b4.hex_3c.Thm_sub_gaussian_integrable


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
theorem _root_.solution {α : Type*} [MeasurableSpace α]
  {M : ℕ} (hM : 0 < M)
  {Y : Fin M → α → ℝ} {σ_sq : ℝ} {μ : Measure α} [IsProbabilityMeasure μ]
  (h_sg : ∀ k, IsSubGaussian (Y k) σ_sq μ) (t : ℝ) :
  ∫ x, Real.exp (t * (⨆ k, Y k x)) ∂μ ≤ M * Real.exp (σ_sq * t^2 / 2) := by
  
  have h_max_exp_bound : ∫ x, Real.exp (t * ⨆ k, Y k x) ∂μ ≤ ∑ k, ∫ x, Real.exp (t * Y k x) ∂μ := by
    rw [ ← MeasureTheory.integral_finsetSum ];
    · refine' MeasureTheory.integral_mono_of_nonneg _ _ _;
      · exact Filter.Eventually.of_forall fun x => Real.exp_nonneg _;
      · refine' MeasureTheory.integrable_finsetSum _ fun i _ => _;
        exact sub_gaussian_integrable (h_sg i) t;
      · filter_upwards [ ] with x;
        
        have h_max_exp : Real.exp (t * ⨆ k, Y k x) ≤ ∑ k, Real.exp (t * Y k x) := by
          have h_max : ∃ k, Y k x = ⨆ k, Y k x := by
            simpa [sSup_range] using
              (IsCompact.sSup_mem
                (isCompact_range <| show Continuous fun k => Y k x from by continuity)
                (Set.nonempty_of_mem <| Set.mem_range_self ⟨0, hM⟩))
          exact le_trans ( by rw [ ← h_max.choose_spec ] ) ( Finset.single_le_sum ( fun k _ => Real.exp_nonneg ( t * Y k x ) ) ( Finset.mem_univ _ ) );
        exact h_max_exp;
    · exact fun k _ => sub_gaussian_integrable ( h_sg k ) t;
  
  have h_sub_gaussian_bound : ∀ k, ∫ x, Real.exp (t * Y k x) ∂μ ≤ Real.exp (σ_sq * t^2 / 2) := by
    intro k
    obtain ⟨hσ_sq, hYk⟩ := h_sg k
    have h_exp_bound : ∫ x, Real.exp (t * Y k x) ∂μ ≤ Real.exp (σ_sq * t^2 / 2) := by
      change ProbabilityTheory.mgf (Y k) μ t ≤ Real.exp (σ_sq * t^2 / 2)
      convert hYk.mgf_le t using 2
      change σ_sq * t ^ 2 / 2 = σ_sq * t ^ 2 / 2
      rfl
    exact h_exp_bound;
  calc
    ∫ x, Real.exp (t * ⨆ k, Y k x) ∂μ
        ≤ ∑ k, ∫ x, Real.exp (t * Y k x) ∂μ := h_max_exp_bound
    _ ≤ ∑ _k : Fin M, Real.exp (σ_sq * t^2 / 2) :=
        Finset.sum_le_sum fun k _ => h_sub_gaussian_bound k
    _ = M * Real.exp (σ_sq * t^2 / 2) := by simp
end TDudley
