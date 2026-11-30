-- Prove2me | solution 1 for OffPolicyDRL.CrossFit.psi_eq_rho_add_phiEff
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-29T18:40:12.831133+00:00
-- url     : https://prove2.me/submissions/aba9212a-97b2-40a5-95f5-8aa3f961328e

import Mathlib
import Definitions.hex_31.hex_d0.Def_OffPolicyDRL_CrossFit_Model

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

private theorem integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

private theorem norm_integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hC

private theorem step_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (k : ℕ) :
    IsMarkovKernel (M.toMDP.stepKernelPow M.πe k) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  induction k with
  | zero =>
    rw [MDP.stepKernelPow]
    infer_instance
  | succ k ih =>
    letI := ih
    rw [MDP.stepKernelPow, MDP.stepKernel]
    infer_instance

private theorem mean_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.toMDP.meanReward := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  exact (stronglyMeasurable_id.integral_kernel (κ := M.Rw)).measurable

private theorem mean_norm_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    ‖M.toMDP.meanReward x‖ ≤ M.Rmax := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  apply norm_integ_bounded (μ := M.Rw x)
  have hm : ∀ᵐ r ∂M.Rw x, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem x
  filter_upwards [hm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2

private theorem value_normalization {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    (1 - M.γ) * (∫ s, M.v s ∂M.ν0e) = M.ρ := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsProbabilityMeasure M.ν0e := hM.prob_ν0e
  let μ := M.ν0e ⊗ₘ M.πe
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let f := M.toMDP.meanReward
  let F (k : ℕ) (x : S × A) := M.γ ^ k * ∫ y, f y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hK (k : ℕ) : IsMarkovKernel (K k) := step_markov M hM k
  have hf : Measurable f := mean_measurable M hM
  have hfn (x : S × A) : ‖f x‖ ≤ M.Rmax := mean_norm_le M hM x
  have hFm (k : ℕ) : Measurable (F k) := by
    letI := hK k
    exact measurable_const.mul (hf.stronglyMeasurable.integral_kernel (κ := K k)).measurable
  have hF (k : ℕ) (x : S × A) : ‖F k x‖ ≤ B k := by
    letI := hK k
    have hmean : ‖∫ y, f y ∂K k x‖ ≤ M.Rmax :=
      norm_integ_bounded (Eventually.of_forall hfn)
    dsimp only [F, B]
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
    exact mul_le_mul_of_nonneg_left hmean (pow_nonneg hM.γ_nonneg _)
  have hγ := summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one
  have hB : Summable B := hγ.mul_right M.Rmax
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hFi (k : ℕ) : Integrable (F k) μ := integ_bounded (hFm k) (hF k)
  have hFn : Summable (fun k => ∫ x, ‖F k x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hB
    intro k
    have hb := norm_integ_bounded (μ := μ) (f := fun x => ‖F k x‖)
      (Eventually.of_forall fun x => by simpa [norm_norm] using hF k x)
    exact (le_abs_self _).trans hb
  have hq : Measurable M.q := by
    change Measurable (fun x => ∑' k, F k x)
    exact Measurable.tsum hFm
  have hqn (x : S × A) : ‖M.q x‖ ≤ ∑' k, B k := by
    change ‖∑' k, F k x‖ ≤ ∑' k, B k
    have hs : Summable (fun k => ‖F k x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hF k x) hB
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => hF k x) hB)
  have hq_integral : (∫ s, M.v s ∂M.ν0e) = ∑' k, ∫ x, F k x ∂μ := by
    have hqi : Integrable M.q μ := integ_bounded hq hqn
    have hv : (∫ x, M.q x ∂μ) = ∫ s, M.v s ∂M.ν0e :=
      Measure.integral_compProd hqi
    rw [← hv]
    exact (integral_tsum_of_summable_integral_norm hFi hFn).symm
  have hcoef (k : ℕ) : (∫ x, F k x ∂μ) =
      M.γ ^ k * ∫ y, f y ∂(M.toMDP.margSA M.ν0e M.πe k) := by
    letI := hK k
    have hInt : Integrable f ((K k) ∘ₘ μ) := integ_bounded hf hfn
    have hcomp : (∫ y, f y ∂((K k) ∘ₘ μ)) = ∫ x, ∫ y, f y ∂K k x ∂μ := by
      rw [Measure.comp_eq_comp_const_apply] at hInt ⊢
      simpa [Kernel.const_apply] using Kernel.integral_comp hInt
    dsimp only [F]
    rw [integral_const_mul, ← hcomp]
    rfl
  have hNum : Summable (fun k => ∫ x, F k x ∂μ) := by
    refine hFn.of_norm_bounded ?_
    exact fun k => norm_integral_le_integral_norm _
  have hGeo : Tendsto (fun T : ℕ => ∑ k ∈ Finset.range (T+1), M.γ ^ k)
      atTop (𝓝 (1 - M.γ)⁻¹) := by
    rw [← tsum_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one]
    exact hγ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hNumLim : Tendsto (fun T : ℕ => ∑ k ∈ Finset.range (T+1),
      M.γ ^ k * ∫ y, f y ∂(M.toMDP.margSA M.ν0e M.πe k))
      atTop (𝓝 (∑' k, ∫ x, F k x ∂μ)) := by
    simp_rw [← hcoef]
    exact hNum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim := (hGeo.inv₀ (inv_ne_zero (sub_ne_zero.mpr (ne_of_gt hM.γ_lt_one)))).mul hNumLim
  have hp : Tendsto (M.toMDP.policyValueT M.γ M.ν0e M.πe) atTop
      (𝓝 ((1 - M.γ) * ∑' k, ∫ x, F k x ∂μ)) := by
    change Tendsto (fun T : ℕ =>
      (∑ k ∈ Finset.range (T+1), M.γ ^ k)⁻¹ *
        ∑ k ∈ Finset.range (T+1), M.γ ^ k * ∫ y, f y ∂(M.toMDP.margSA M.ν0e M.πe k))
      atTop (𝓝 ((1 - M.γ) * ∑' k, ∫ x, F k x ∂μ))
    simpa only [inv_inv] using hlim
  rw [hq_integral]
  exact hp.limUnder_eq.symm

theorem psi_identity {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (o : S × A × ℝ × S) :
    M.ψ M.w M.q o = M.ρ + M.φeff o := by
  change ((1 - M.γ) * ∫ s, M.v s ∂M.ν0e) + M.φeff o = M.ρ + M.φeff o
  rw [value_normalization M hM]

end OffPolicyDRL.CrossFit

open OffPolicyDRL.CrossFit


theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (o : S × A × ℝ × S) :
    M.ψ M.w M.q o = M.ρ + M.φeff o :=
  OffPolicyDRL.CrossFit.psi_identity M hM o

