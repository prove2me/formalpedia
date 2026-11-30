-- Prove2me | solution 1 for GlobalTheory.ConvSer.csub_hasSum_and_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:38:01.245803+00:00
-- url     : https://prove2.me/submissions/572b5321-75ce-4dcf-a3d8-286ab633c6ca

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds
import Theorems.hex_63.hex_dd.Thm_GlobalTheory_ConvSer_SubstSum_exists_decay
import Theorems.hex_da.hex_b1.Thm_GlobalTheory_ConvSer_SubstSum_tendsto_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory.ConvSer.SubstSum
namespace GlobalTheory.ConvSer
theorem _root_.solution :
    ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (σ τ : Type) [Fintype σ] (s : σ → MvPowerSeries τ K) (S : MvPowerSeries σ K), (∀ i, Small (s i)) → Bdd S → (∀ μ, HasSum (fun ν : σ →₀ ℕ => MvPowerSeries.coeff ν S * MvPowerSeries.coeff μ (∏ i, s i ^ ν i)) (MvPowerSeries.coeff μ (csub s S))) ∧ Bdd (csub s S) ∧ (Intg S → Intg (csub s S)) ∧ (Intg S → MvPowerSeries.constantCoeff S = 0 → Small (csub s S)) := by
  intro K _ _ _ σ τ _ s S hs hS
  obtain ⟨θ, h0, h1, hθ⟩ := exists_decay s hs
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ ν, ‖MvPowerSeries.coeff ν S‖ ≤ C := hS
  set t : (τ →₀ ℕ) → (σ →₀ ℕ) → K := fun μ ν =>
    MvPowerSeries.coeff ν S * MvPowerSeries.coeff μ (∏ i, s i ^ ν i) with ht
  have hprod1 : ∀ (ν : σ →₀ ℕ) μ, ‖MvPowerSeries.coeff μ (∏ i, s i ^ ν i)‖ ≤ 1 := fun ν μ =>
    (hθ ν μ).trans (pow_le_one₀ h0 h1.le)
  have hsum : ∀ μ, HasSum (t μ) (MvPowerSeries.coeff μ (csub s S)) := by
    intro μ
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    have htend : Filter.Tendsto (t μ) Filter.cofinite (nhds 0) := by
      refine squeeze_zero_norm (a := fun ν => max C 0 * θ ^ (ν.degree - μ.degree))
        (fun ν => ?_) ?_
      · rw [ht, norm_mul]
        exact mul_le_mul ((hC ν).trans (le_max_left _ _)) (hθ ν μ) (norm_nonneg _) hC0
      · have h : Filter.Tendsto (fun ν : σ →₀ ℕ => θ ^ (ν.degree - μ.degree))
            Filter.cofinite (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp
            ((Filter.tendsto_sub_atTop_nat μ.degree).comp tendsto_degree)
        simpa using h.const_mul (max C 0)
    have heq : MvPowerSeries.coeff μ (csub s S) = ∑' ν, t μ ν := rfl
    rw [heq]
    exact (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero htend).hasSum
  have hbound : ∀ B : ℝ, 0 ≤ B → (∀ μ ν, ‖t μ ν‖ ≤ B) →
      ∀ μ, ‖MvPowerSeries.coeff μ (csub s S)‖ ≤ B := fun B hB h μ => by
    rw [← (hsum μ).tsum_eq]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB (h μ)
  have hterm : ∀ μ ν, ‖t μ ν‖ ≤ ‖MvPowerSeries.coeff ν S‖ := fun μ ν => by
    rw [ht, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hprod1 ν μ)
  have hintg : Intg S → Intg (csub s S) := fun hI =>
    hbound 1 zero_le_one fun μ ν => (hterm μ ν).trans (hI ν)
  refine ⟨hsum, ?_, hintg, fun hI h00 => ?_⟩
  · exact Exists.intro (max C 0) (hbound _ (le_max_right _ _) fun μ ν =>
      (hterm μ ν).trans ((hC ν).trans (le_max_left _ _)))
  · have hc : ‖MvPowerSeries.coeff 0 (csub s S)‖ ≤ θ := by
      rw [← (hsum 0).tsum_eq]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg h0 fun ν => ?_
      by_cases hν : ν = 0
      · subst hν
        simp [ht, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h00, h0]
      · rw [ht, norm_mul]
        have hd : 1 ≤ ν.degree - (0 : τ →₀ ℕ).degree := by
          have a := (Finsupp.degree_eq_zero_iff ν).not.2 hν
          rw [map_zero]
          omega
        calc ‖MvPowerSeries.coeff ν S‖ * ‖MvPowerSeries.coeff 0 (∏ i, s i ^ ν i)‖
            ≤ 1 * θ := mul_le_mul (hI ν)
              ((hθ ν 0).trans ((pow_le_pow_of_le_one h0 h1.le hd).trans_eq (pow_one θ)))
              (norm_nonneg _) zero_le_one
          _ = θ := one_mul θ
    exact And.intro (hintg hI)
      (by rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hc.trans_lt h1)
end GlobalTheory.ConvSer
