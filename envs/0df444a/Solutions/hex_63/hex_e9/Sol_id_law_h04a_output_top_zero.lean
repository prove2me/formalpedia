-- Prove2me | solution 1 for id_law_h04a_output_top_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T06:34:05.659838+00:00
-- url     : https://prove2.me/submissions/bdffe127-c10a-485d-b872-6858b5a5befb

import Theorems.hex_30.hex_b8.Thm_id_law_h04a_input_packaging
import Theorems.hex_a6.hex_be.Thm_Kyprianou_Ch10_Grey_compact_weighted_laplace_cluster_representation
import Theorems.hex_8f.hex_62.Thm_Kyprianou_Ch10_Grey_compensated_laplace_kernel_uniform_origin_bound
import Theorems.hex_86.hex_0d.Thm_Kyprianou_Ch10_Grey_continuous_compensated_laplace_kernel_extended
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.ENNReal.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The `M{⊤} = 0` lemma: the finite measure `M` that H-04a produces from the L1 root
data (via the H-R0 packaging) gives no mass to the point at infinity. Proof: take
`q → 0+` along `q n = 1/(n+1)` in the kernel identity. The kernel tends to `0` at every
finite point and to `-1` at `⊤`, uniformly bounded (donor bound for finite `z`);
dominated convergence gives `∫ k(q,·) → -(M{⊤}).toReal`, while the right side tends to
`0` since `ψ q = log L(q) → log 1 = 0`. This ABSORBS H-R1 (apply H-04a). -/
theorem solution
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (M : FiniteMeasure Mass) (ψ : Time → ℝ),
      ψ = (fun q : Time => Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ).toReal) ∧
      (∀ q : Time, 0 < q →
        (∫ z, (if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
          (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
            (1-Real.exp (-z.toReal))^2) ∂(M : Measure Mass)) =
          ψ q - ψ 0 + (q:ℝ)*(ψ 0 - ψ 1)) ∧
      (M : Measure Mass) {⊤} = 0 := by
  obtain ⟨μ', c, d, ψ, hfin, hc, hψ, hA⟩ := id_law_h04a_input_packaging μ μₙ hμ hroot φ hφ
  have _ := hfin
  obtain ⟨M, hid⟩ := Kyprianou.Ch10.Grey.compact_weighted_laplace_cluster_representation μ' c hc d ψ hA
  refine ⟨M, ψ, hψ, hid, ?_⟩
  set q : ℕ → Time := fun n => 1 / ((n : ℝ≥0) + 1) with hq_def
  have hq_pos : ∀ n, 0 < q n := by
    intro n; show (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1); positivity
  have hq_le : ∀ n, q n ≤ 1 := by
    intro n; show (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)
  have hq_tendsto : Tendsto q atTop (𝓝 0) := by
    rw [hq_def]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hq_coe_tendsto : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 0) := by
    have h := (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp hq_tendsto
    simpa only [NNReal.coe_zero, Function.comp_def] using h
  have hq_pos_real : ∀ n, (0 : ℝ) < (q n : ℝ) := fun n => NNReal.coe_pos.mpr (hq_pos n)
  have hq_le_real : ∀ n, (q n : ℝ) ≤ 1 := fun n => by exact_mod_cast hq_le n
  have hCge : (1 : ℝ) ≤ 8 + 2 / (1 - Real.exp (-1)) ^ 2 := by
    have h1 : (0 : ℝ) ≤ 2 / (1 - Real.exp (-1)) ^ 2 := by positivity
    linarith
  have hbound : ∀ (n : ℕ) (z : Mass), ‖(if z = 0 then (q n : ℝ) * ((q n : ℝ) - 1) / 2 else if z = ⊤ then (q n : ℝ) - 1 else
      (Real.exp (-((q n : ℝ) * z.toReal)) - 1 + (q n : ℝ) * (1 - Real.exp (-z.toReal))) /
        (1 - Real.exp (-z.toReal)) ^ 2)‖ ≤ 8 + 2 / (1 - Real.exp (-1)) ^ 2 := by
    intro n z
    by_cases hz0 : z = 0
    · rw [if_pos hz0, Real.norm_eq_abs]
      have h1 : |(q n : ℝ) * ((q n : ℝ) - 1) / 2| ≤ 1 / 8 := by
        have h2 : (q n : ℝ) * (1 - (q n : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((q n : ℝ) - 1 / 2)]
        have h3 : (q n : ℝ) * ((q n : ℝ) - 1) / 2 = -((q n : ℝ) * (1 - (q n : ℝ)) / 2) := by ring
        have h4 : (0 : ℝ) ≤ (q n : ℝ) * (1 - (q n : ℝ)) / 2 :=
          div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (by linarith [hq_le_real n])) (by norm_num)
        rw [h3, abs_neg, abs_of_nonneg h4]; linarith
      linarith [h1, hCge]
    · by_cases hzT : z = ⊤
      · rw [if_neg hz0, if_pos hzT, Real.norm_eq_abs, abs_of_nonpos (by linarith [hq_le_real n])]
        have h1 : (1 : ℝ) - (q n : ℝ) ≤ 1 := by linarith [NNReal.coe_nonneg (q n)]
        linarith [h1, hCge]
      · rw [if_neg hz0, if_neg hzT, Real.norm_eq_abs]
        exact Kyprianou.Ch10.Grey.compensated_laplace_kernel_uniform_origin_bound (q n : ℝ) z.toReal
          (hq_pos_real n) (hq_le_real n) (ENNReal.toReal_pos hz0 hzT)
  have hmeas : ∀ n, AEStronglyMeasurable (fun z : Mass => (if z = 0 then (q n : ℝ) * ((q n : ℝ) - 1) / 2 else if z = ⊤ then (q n : ℝ) - 1 else
      (Real.exp (-((q n : ℝ) * z.toReal)) - 1 + (q n : ℝ) * (1 - Real.exp (-z.toReal))) /
        (1 - Real.exp (-z.toReal)) ^ 2)) (M : Measure Mass) := by
    intro n
    exact (Kyprianou.Ch10.Grey.continuous_compensated_laplace_kernel_extended (q n : ℝ) (hq_pos_real n)).measurable.aestronglyMeasurable
  have hlim : ∀ z : Mass, Tendsto (fun n => (if z = 0 then (q n : ℝ) * ((q n : ℝ) - 1) / 2 else if z = ⊤ then (q n : ℝ) - 1 else
      (Real.exp (-((q n : ℝ) * z.toReal)) - 1 + (q n : ℝ) * (1 - Real.exp (-z.toReal))) /
        (1 - Real.exp (-z.toReal)) ^ 2)) atTop (𝓝 (if z = ⊤ then (-1 : ℝ) else 0)) := by
    intro z
    by_cases hzT : z = ⊤
    · subst hzT
      simp only [show (⊤ : Mass) ≠ 0 by simp, if_pos, if_false]
      simpa using hq_coe_tendsto.sub tendsto_const_nhds
    · by_cases hz0 : z = 0
      · subst hz0
        simp only [if_pos, if_false, hzT]
        simpa using (hq_coe_tendsto.mul (hq_coe_tendsto.sub tendsto_const_nhds)).div_const 2
      · simp only [if_false, hz0, hzT]
        have hzpos : (0 : ℝ) < z.toReal := ENNReal.toReal_pos hz0 hzT
        have hnum : Tendsto (fun n => Real.exp (-((q n : ℝ) * z.toReal)) - 1 + (q n : ℝ) * (1 - Real.exp (-z.toReal))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n => Real.exp (-((q n : ℝ) * z.toReal))) atTop (𝓝 1) := by
            have h2 : Tendsto (fun n => -((q n : ℝ) * z.toReal)) atTop (𝓝 0) := by
              have h : Tendsto (fun n => (q n : ℝ) * z.toReal) atTop (𝓝 (0 * z.toReal)) :=
                hq_coe_tendsto.mul tendsto_const_nhds
              simpa using h.neg
            simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h2
          have h4 : Tendsto (fun n => (q n : ℝ) * (1 - Real.exp (-z.toReal))) atTop (𝓝 0) := by
            have h : Tendsto (fun n => (q n : ℝ) * (1 - Real.exp (-z.toReal)))
                atTop (𝓝 (0 * (1 - Real.exp (-z.toReal)))) :=
              hq_coe_tendsto.mul tendsto_const_nhds
            simpa using h
          simpa using (h1.sub (tendsto_const_nhds (x := (1 : ℝ)))).add h4
        have hden_ne : (1 - Real.exp (-z.toReal)) ^ 2 ≠ 0 := by
          have he : Real.exp (-z.toReal) < 1 := by rw [Real.exp_lt_one_iff]; linarith
          exact pow_ne_zero 2 (by linarith)
        simpa only [Pi.div_def, zero_div] using hnum.div tendsto_const_nhds hden_ne
  have hCint : Integrable (fun _ : Mass => 8 + 2 / (1 - Real.exp (-1)) ^ 2) (M : Measure Mass) :=
    integrable_const _
  have hDCT := tendsto_integral_of_dominated_convergence (μ := (M : Measure Mass))
    (fun _ => 8 + 2 / (1 - Real.exp (-1)) ^ 2) hmeas hCint
    (fun n => Filter.Eventually.of_forall fun z => hbound n z) (Filter.Eventually.of_forall hlim)
  have hInt : (∫ z, (if z = ⊤ then (-1 : ℝ) else 0) ∂(M : Measure Mass)) =
      -((M : Measure Mass) {⊤}).toReal := by
    have h1 : (fun z : Mass => (if z = ⊤ then (-1 : ℝ) else 0)) =
        Set.indicator {⊤} (fun _ => (-1 : ℝ)) := by
      funext z; by_cases hz : z = ⊤ <;> simp [Set.indicator, hz]
    rw [h1, MeasureTheory.integral_indicator_const _ (measurableSet_singleton ⊤)]
    show ((M : Measure Mass) {⊤}).toReal • (-1 : ℝ) = -((M : Measure Mass) {⊤}).toReal
    rw [smul_eq_mul, mul_neg, mul_one]
  rw [hInt] at hDCT
  have hψ0 : ψ 0 = 0 := by
    have hL0 : (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(((0 : Time)) : ℝ) * (z : ℝ))) ∂μ) = 1 := by
      simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_one, measure_univ]
    rw [hψ]
    show Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(((0 : Time)) : ℝ) * (z : ℝ))) ∂μ).toReal = 0
    rw [hL0, ENNReal.toReal_one, Real.log_one]
  have hL : Tendsto (fun n => (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q n : ℝ) * (z : ℝ))) ∂μ).toReal) atTop (𝓝 1) := by
    have hmeasL : ∀ n, Measurable (fun z : ℝ≥0 => ENNReal.ofReal (Real.exp ((-(q n : ℝ) * (z : ℝ))))) := by
      intro n; measurability
    have hboundL : ∀ n, (fun z : ℝ≥0 => ENNReal.ofReal (Real.exp ((-(q n : ℝ) * (z : ℝ))))) ≤ᵐ[μ] (fun _ => 1) := by
      intro n; filter_upwards with z
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)))
    have hfinL : (∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂μ) ≠ ⊤ := by
      rw [lintegral_one, measure_univ]; exact ENNReal.one_ne_top
    have hlimL : ∀ᵐ (z : ℝ≥0) ∂μ, Tendsto (fun n => ENNReal.ofReal (Real.exp ((-(q n : ℝ) * (z : ℝ))))) atTop (𝓝 1) := by
      filter_upwards with z
      have h1 : Tendsto (fun n => Real.exp ((-(q n : ℝ) * (z : ℝ)))) atTop (𝓝 1) := by
        have h2 : Tendsto (fun n => (-(q n : ℝ) * (z : ℝ))) atTop (𝓝 0) := by
          have h : Tendsto (fun n => (q n : ℝ) * (z : ℝ)) atTop (𝓝 (0 * (z : ℝ))) :=
            hq_coe_tendsto.mul tendsto_const_nhds
          simpa using h.neg
        simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h2
      simpa only [Function.comp_def, ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp h1
    have h5 := tendsto_lintegral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ≥0∞)) hmeasL hboundL hfinL hlimL
    rw [lintegral_one, measure_univ] at h5
    simpa only [Function.comp_def, ENNReal.toReal_one] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h5
  have hψlim : Tendsto (fun n => ψ (q n)) atTop (𝓝 (ψ 0)) := by
    rw [hψ0]
    have h3 : Tendsto (fun n => Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q n : ℝ) * (z : ℝ))) ∂μ).toReal) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hL
    simpa [hψ, Real.log_one] using h3
  have hRHS : Tendsto (fun n => ψ (q n) - ψ 0 + (q n : ℝ) * (ψ 0 - ψ 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ψ (q n) - ψ 0) atTop (𝓝 (ψ 0 - ψ 0)) :=
      hψlim.sub tendsto_const_nhds
    have h2 : Tendsto (fun n => (q n : ℝ) * (ψ 0 - ψ 1)) atTop (𝓝 0) := by
      have h : Tendsto (fun n => (q n : ℝ) * (ψ 0 - ψ 1)) atTop (𝓝 (0 * (ψ 0 - ψ 1))) :=
        hq_coe_tendsto.mul tendsto_const_nhds
      simpa using h
    simpa using h1.add h2
  have hEq : (fun n => ∫ z, (if z = 0 then (q n : ℝ) * ((q n : ℝ) - 1) / 2 else if z = ⊤ then (q n : ℝ) - 1 else
      (Real.exp (-((q n : ℝ) * z.toReal)) - 1 + (q n : ℝ) * (1 - Real.exp (-z.toReal))) /
        (1 - Real.exp (-z.toReal)) ^ 2) ∂(M : Measure Mass)) =ᶠ[atTop]
      (fun n => ψ (q n) - ψ 0 + (q n : ℝ) * (ψ 0 - ψ 1)) :=
    Filter.Eventually.of_forall fun n => hid (q n) (hq_pos n)
  have hDCT' := hDCT.congr' hEq
  have hzero : -((M : Measure Mass) {⊤}).toReal = 0 := tendsto_nhds_unique hDCT' hRHS
  have hMtop : (M : Measure Mass) {⊤} = 0 := by
    have hne : (M : Measure Mass) {⊤} ≠ ⊤ := measure_ne_top _ _
    have h0 : ((M : Measure Mass) {⊤}).toReal = 0 := by linarith
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hne
  exact hMtop
