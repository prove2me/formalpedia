-- Prove2me | solution 1 for GeneralSocialAgents.proposition_1_unbiased_asymptotically_normal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:51:26.542863+00:00
-- url     : https://prove2.me/submissions/e6cda22a-6b2e-4013-8c0f-64981f7d4c4e

import Theorems.hex_da.hex_af.Thm_GeneralSocialAgents_footnote_18_conditional_unbiasedness
import Theorems.hex_3f.hex_af.Thm_GeneralSocialAgents_footnote_18_variance_decomposition

namespace GeneralSocialAgents.Prop1Main
open MeasureTheory ProbabilityTheory GeneralSocialAgents

/-- `E[Λ(s_i)] = Λ̄`: the setting of every cell has law `π`. -/
lemma integral_Lambda_s {X Y Ω : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : PMF X) (P Q₁ Q₂ : X → PMF Y) (s : ℕ → Ω → X) (y : ℕ → ℕ → Ω → Y)
    (hS : IsSamplingModel μ π P s y) (i : ℕ) :
    ∫ ω, Lambda P Q₁ Q₂ (s i ω) ∂μ = LambdaBar π P Q₁ Q₂ := by
  have hC : Measurable fun ω => (s i ω, fun j => y i j ω) :=
    (hS.measurable_s i).prodMk (measurable_pi_lambda _ fun j => hS.measurable_y i j)
  have hφ : Measurable fun p : X × (ℕ → Y) => Lambda P Q₁ Q₂ p.1 :=
    (Measurable.of_discrete (f := Lambda P Q₁ Q₂)).comp measurable_fst
  have h1 : ∫ ω, Lambda P Q₁ Q₂ (s i ω) ∂μ = ∫ p, Lambda P Q₁ Q₂ p.1 ∂(cellLaw π P) := by
    rw [← hS.law i, integral_map hC.aemeasurable hφ.aestronglyMeasurable]
  rw [h1, cellLaw, integral_finsetSum_measure]
  · unfold LambdaBar
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, Measure.dirac_prod,
      (measurableEmbedding_prodMk_left x).integral_map]
    simp
  · intro x _
    rw [Measure.dirac_prod]
    exact ((measurableEmbedding_prodMk_left x).integrable_map_iff.2
      (integrable_const (Lambda P Q₁ Q₂ x))).smul_measure (PMF.apply_ne_top π x)

end GeneralSocialAgents.Prop1Main

open MeasureTheory ProbabilityTheory Filter GeneralSocialAgents
open scoped ENNReal NNReal

theorem solution
    {X Y Ω : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : PMF X) (P Q₁ Q₂ : X → PMF Y) (m : X → ℕ) (s : ℕ → Ω → X) (y : ℕ → ℕ → Ω → Y)
    (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (hS : IsSamplingModel μ π P s y) :
    (∀ n, 1 ≤ n → Integrable (LambdaBarS Q₁ Q₂ m s y n) μ ∧
      ∫ ω, LambdaBarS Q₁ Q₂ m s y n ω ∂μ = LambdaBar π P Q₁ Q₂) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (LambdaBarS Q₁ Q₂ m s y n ω - LambdaBar π P Q₁ Q₂))
      atTop id (fun _ => μ) (gaussianReal 0 (sigmaSq π P Q₁ Q₂ m).toNNReal) := by
  obtain ⟨hind, hident, -, hvar⟩ :=
    footnote_18_variance_decomposition π P Q₁ Q₂ m s y hm hπ hA3 hS
  obtain ⟨hcond1, hcond2⟩ :=
    footnote_18_conditional_unbiasedness π P Q₁ Q₂ m s y hm hπ hA3 hS
  -- Step 1: every `Λ̂_{s_i}` has mean `Λ̄` (tower property + law of `s_i`).
  have hmean : ∀ i, ∫ ω, LambdaHat Q₁ Q₂ m s y i ω ∂μ = LambdaBar π P Q₁ Q₂ := by
    intro i
    have hle : MeasurableSpace.comap (s i) (inferInstance : MeasurableSpace X) ≤
        ‹MeasurableSpace Ω› := (hS.measurable_s i).comap_le
    rw [← integral_condExp hle, integral_congr_ae (hcond1 i).2]
    exact Prop1Main.integral_Lambda_s π P Q₁ Q₂ s y hS i
  refine ⟨fun n hn => ⟨(hcond2 n hn).1, ?_⟩, ?_⟩
  · -- Step 2: unbiasedness by linearity.
    show ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, LambdaHat Q₁ Q₂ m s y i ω ∂μ = _
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hcond1 i).1]
    simp_rw [hmean]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                          positivity), one_mul]
  · -- Step 3: the central limit theorem for the i.i.d. `Λ̂_{s_i}`.
    have hL2 : MemLp (LambdaHat Q₁ Q₂ m s y 0) 2 μ :=
      (evariance_lt_top_iff_memLp (hident 0).aemeasurable_fst.aestronglyMeasurable).1 (hvar 0).1
    have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (Var[LambdaHat Q₁ Q₂ m s y 0; μ]).toNNReal)
        (gaussianReal 0 (sigmaSq π P Q₁ Q₂ m).toNNReal) := by
      rw [(hvar 0).2]; exact HasLaw.id
    have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL2 hind hident
    have hfun : (fun (n : ℕ) ω => Real.sqrt n * (LambdaBarS Q₁ Q₂ m s y n ω - LambdaBar π P Q₁ Q₂)) =
        fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n, LambdaHat Q₁ Q₂ m s y k ω -
          n * ∫ ω, LambdaHat Q₁ Q₂ m s y 0 ω ∂μ) := by
      funext n ω
      rw [hmean 0]
      show Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, LambdaHat Q₁ Q₂ m s y i ω -
        LambdaBar π P Q₁ Q₂) = _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
        have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
        obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt n := ⟨_, rfl⟩
        rw [← ht] at hs hs0 ⊢
        rw [← hs]
        field_simp
    rw [hfun]
    exact clt
