-- Prove2me | solution 1 for id_law_h04a_triplet_readout
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T07:24:21.956975+00:00
-- url     : https://prove2.me/submissions/bca2081c-5265-4434-919d-6ca46d441135

import Theorems.hex_63.hex_e9.Thm_id_law_h04a_output_top_zero
import Theorems.hex_ba.hex_77.Thm_Kyprianou_Ch10_Grey_branching_triplet_from_compensated_compact_representation
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Real

open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

/-- H-R3: apply C-08 to the lemma's `M` and read off `(d, σ², killing)`: killing `= 0` from
`ψ 0 = 0`, `σ² = 0` from `ψ ≤ 0` at large `q`, drift `d = T.drift` by the compensated identity. -/
theorem solution
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (T : Mechanism.Parameters) (ψ : Time → ℝ) (d : ℝ),
      ψ = (fun q : Time => Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ).toReal) ∧
      Mechanism.psi T = ψ ∧ T.killing = 0 ∧ T.gaussianVariance = 0 ∧ d = T.drift ∧
      ∀ q : Time, 0 < q → ψ q = -d * (q : ℝ) + ∫ z : ℝ≥0, Mechanism.jumpIntegrand q z ∂ T.jumps := by
  obtain ⟨M, ψ, hψ, hid, htop⟩ := id_law_h04a_output_top_zero μ μₙ hμ hroot φ hφ
  have hψ0 : ψ 0 = 0 := by
    have hL0 : (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(((0 : Time)) : ℝ) * (z : ℝ))) ∂μ) = 1 := by
      simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_one, measure_univ]
    rw [hψ]
    show Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(((0 : Time)) : ℝ) * (z : ℝ))) ∂μ).toReal = 0
    rw [hL0, ENNReal.toReal_one, Real.log_one]
  have hψle : ∀ q : Time, ψ q ≤ 0 := by
    intro q
    rw [hψ]
    apply Real.log_nonpos ENNReal.toReal_nonneg
    have hle : (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ) ≤ 1 := by
      have h2 : (∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂μ) = 1 := by rw [lintegral_one, measure_univ]
      rw [← h2]
      apply lintegral_mono_ae
      filter_upwards with z
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)))
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  obtain ⟨T, hT⟩ := Kyprianou.Ch10.Grey.branching_triplet_from_compensated_compact_representation
    (M : Measure Mass) htop ψ hψ0.le hid
  have hkill : T.killing = 0 := by
    have h1 : Mechanism.psi T 0 = -(T.killing : ℝ) := by
      simp [Mechanism.psi, Mechanism.jumpIntegrand]
    exact NNReal.coe_eq_zero.mp (neg_eq_zero.mp (by rw [← h1, hT, hψ0]))
  have hIci : T.jumps (Set.Ici (1 : ℝ≥0)) < ⊤ := by
    calc T.jumps (Set.Ici (1 : ℝ≥0))
        = ∫⁻ _ in Set.Ici (1 : ℝ≥0), (1 : ℝ≥0∞) ∂ T.jumps := (setLIntegral_one _).symm
      _ ≤ ∫⁻ z in Set.Ici (1 : ℝ≥0), min (1 : ℝ≥0∞) ((z : ℝ≥0∞) ^ (2 : ℕ)) ∂ T.jumps := setLIntegral_mono' measurableSet_Ici (fun z hz => le_min le_rfl (one_le_pow₀ (by exact_mod_cast hz)))
      _ ≤ ∫⁻ z, min (1 : ℝ≥0∞) ((z : ℝ≥0∞) ^ (2 : ℕ)) ∂ T.jumps := setLIntegral_le_lintegral _ _
      _ < ⊤ := T.second_order_integrable
  have hJlb : ∀ q : Time, -(T.jumps (Set.Ici (1 : ℝ≥0))).toReal ≤
      ∫ z : ℝ≥0, Mechanism.jumpIntegrand q z ∂ T.jumps := by
    intro q
    have h1 : ∀ z : ℝ≥0, -(Set.indicator (Set.Ici (1 : ℝ≥0)) (fun _ => (1 : ℝ)) z) ≤
        Mechanism.jumpIntegrand q z := by
      intro z
      by_cases hz : (1 : ℝ≥0) ≤ z
      · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hz), Mechanism.jumpIntegrand, if_neg (not_lt.mpr hz)]
        have h := Real.exp_nonneg (-(q : ℝ) * (z : ℝ))
        linarith
      · simp only [Set.indicator_of_notMem (fun h => hz (Set.mem_Ici.mp h)), Mechanism.jumpIntegrand, if_pos (not_le.mp hz)]
        have h := Real.add_one_le_exp (-(q : ℝ) * (z : ℝ))
        linarith
    have h2 : Integrable (fun z : ℝ≥0 => -(Set.indicator (Set.Ici (1 : ℝ≥0)) (fun _ => (1 : ℝ)) z)) T.jumps :=
      ((integrable_indicator_iff measurableSet_Ici).mpr (integrableOn_const hIci.ne)).neg
    have h3 := integral_mono_ae h2 ((Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).1 q) (ae_of_all _ h1)
    have h4 : (∫ z : ℝ≥0, -(Set.indicator (Set.Ici (1 : ℝ≥0)) (fun _ => (1 : ℝ)) z) ∂ T.jumps) = -(T.jumps (Set.Ici (1 : ℝ≥0))).toReal := by
      rw [integral_neg, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one, measureReal_def]
    rw [h4] at h3
    exact h3
  have hσ : T.gaussianVariance = 0 := by
    by_contra hne
    have hσpos : (0 : ℝ) < (T.gaussianVariance : ℝ) := by
      have hlt : (0 : ℝ≥0) < T.gaussianVariance := lt_of_le_of_ne zero_le (Ne.symm hne)
      exact_mod_cast hlt
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, 1 ≤ r ∧ |T.drift| + (T.killing : ℝ) +
        (T.jumps (Set.Ici (1 : ℝ≥0))).toReal + 1 ≤ (T.gaussianVariance : ℝ) * r / 2 := by
      refine ⟨max 1 (2 * (|T.drift| + (T.killing : ℝ) + (T.jumps (Set.Ici (1 : ℝ≥0))).toReal + 1) /
        (T.gaussianVariance : ℝ)), le_max_left _ _, ?_⟩
      have hle := le_max_right (1 : ℝ) (2 * (|T.drift| + (T.killing : ℝ) +
        (T.jumps (Set.Ici (1 : ℝ≥0))).toReal + 1) / (T.gaussianVariance : ℝ))
      rw [div_le_iff₀ hσpos] at hle
      linarith
    obtain ⟨q₀, hq₀r⟩ : ∃ q₀ : Time, (q₀ : ℝ) = r := ⟨Real.toNNReal r, Real.coe_toNNReal r (by linarith)⟩
    have hle0 := hψle q₀
    have hge : (1 : ℝ) ≤ ψ q₀ := by
      have hJ := hJlb q₀
      have hpsi : Mechanism.psi T q₀ = -(T.killing : ℝ) - T.drift * (q₀ : ℝ) + (T.gaussianVariance : ℝ) * (q₀ : ℝ) ^ 2 / 2 + ∫ z : ℝ≥0, Mechanism.jumpIntegrand q₀ z ∂ T.jumps := by
        simp only [Mechanism.psi]
      rw [← hT, hpsi, hq₀r]
      have hknn : (0 : ℝ) ≤ (T.killing : ℝ) := NNReal.coe_nonneg _
      have hCnn : (0 : ℝ) ≤ (T.jumps (Set.Ici (1 : ℝ≥0))).toReal := ENNReal.toReal_nonneg
      have e1 : -T.drift * r ≥ -|T.drift| * r := by
        have h := mul_le_mul_of_nonneg_right (le_abs_self T.drift) (by linarith : (0 : ℝ) ≤ r)
        linarith
      have e2 : (T.gaussianVariance : ℝ) * r ^ 2 / 2 ≥ r * (|T.drift| + (T.killing : ℝ) + (T.jumps (Set.Ici (1 : ℝ≥0))).toReal + 1) := by
        have h := mul_le_mul_of_nonneg_left hr2 (by linarith : (0 : ℝ) ≤ r)
        linarith [h]
      have e3 : (0 : ℝ) ≤ (T.killing : ℝ) * (r - 1) := mul_nonneg hknn (by linarith)
      have e4 : (0 : ℝ) ≤ (T.jumps (Set.Ici (1 : ℝ≥0))).toReal * (r - 1) := mul_nonneg hCnn (by linarith)
      linarith [e1, e2, hJ, e3, e4, hr1]
    linarith
  refine ⟨T, ψ, T.drift, hψ, hT, hkill, hσ, rfl, ?_⟩
  intro q _
  rw [← hT]
  simp [Mechanism.psi, hkill, hσ]
