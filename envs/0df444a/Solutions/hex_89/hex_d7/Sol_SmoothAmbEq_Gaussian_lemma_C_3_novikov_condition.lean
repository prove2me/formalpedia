-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.lemma_C_3_novikov_condition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:28:12.815188+00:00
-- url     : https://prove2.me/submissions/9c27aa9a-c28e-4c76-a388-876b0eb3e0ac

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Theorems.hex_ce.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_C_2
import Theorems.hex_2e.hex_4a.Thm_SmoothAmbEq_Gaussian_eq_C_2
import Theorems.hex_c5.hex_b4.Thm_SmoothAmbEq_Gaussian_betaZ_flow
import Theorems.hex_5e.hex_6a.Thm_SmoothAmbEq_Gaussian_betaZ_hasLaw
import Theorems.hex_38.hex_74.Thm_SmoothAmbEq_Gaussian_brownian_exp_moment

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Novi
open SmoothAmbEq.Gaussian

lemma zeta_pos (M : Model) {t : ℝ} (ht : 0 ≤ t) : 0 < M.ζ t := by
  have := M.hσ; have := M.hσ₀; unfold Model.ζ; positivity

lemma zeta_anti (M : Model) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) : M.ζ s ≤ M.ζ t := by
  have := M.hσ; have := M.hσ₀
  unfold Model.ζ
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [sq_nonneg M.σ₀]

lemma zeta_le (M : Model) {t : ℝ} (ht : 0 ≤ t) : M.ζ t ≤ M.σ₀ ^ 2 := by
  have h0 : M.ζ 0 = M.σ₀ ^ 2 := by
    have := M.hσ; unfold Model.ζ; field_simp; ring
  rw [← h0]; exact zeta_anti M le_rfl ht

lemma path_bound (M : Model) {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (z K h : ℝ) (hK : 0 ≤ K) (hh : 0 ≤ h)
    {t : ℝ} (ht : t ∈ Ico 0 M.T) (f₁ f₂ : ℝ → ℝ) (hf₁ : ∀ u, |f₁ u| ≤ K) (hf₂ : ∀ u, |f₂ u| ≤ K)
    (ω : Ω) (hω : Continuous (fun v => W v ω)) :
    1 / 2 * ∫ u in t..min (t + h) M.T, (f₁ u * betaZ M W z 0 M.β₀ u ω + f₂ u) ^ 2 ≤
      h * (3 * K ^ 2 * M.σ₀ ^ 4 * z ^ 2 * (M.σ ^ 4)⁻¹ * h ^ 2 + K ^ 2)
        + (3 * K ^ 2 * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * h) * (betaZ M W z 0 M.β₀ t ω) ^ 2
        + 3 * K ^ 2 * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹ *
          ∫ u in (0 : ℝ)..h, (W (t.toNNReal + u.toNNReal) ω - W t.toNNReal ω) ^ 2 := by
  obtain ⟨ht0, htT⟩ := ht
  have hσ := M.hσ; have hσ₀ := M.hσ₀
  set τ := min (t + h) M.T with hτ
  have hτ1 : t ≤ τ := le_min (by linarith) htT.le
  have hτ2 : τ ≤ t + h := min_le_left _ _
  set b := betaZ M W z 0 M.β₀ t ω with hb
  set Wd : ℝ → ℝ := fun u => W u.toNNReal ω - W t.toNNReal ω with hWd
  have hWdc : Continuous Wd := (hω.comp continuous_real_toNNReal).sub continuous_const
  have hζT := zeta_pos M M.hT.le
  have hζt := zeta_pos M ht0
  have hinv : (M.ζ t ^ 2)⁻¹ ≤ (M.ζ M.T ^ 2)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ hζT.le (zeta_anti M ht0 htT.le) 2
  set A0 := 2 * K ^ 2 * (3 * M.σ₀ ^ 4 * ((M.ζ M.T ^ 2)⁻¹ * b ^ 2 + z ^ 2 * (M.σ ^ 4)⁻¹ * h ^ 2))
    + 2 * K ^ 2 with hA0
  set c6 := 2 * K ^ 2 * (3 * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹) with hc6
  have hA0n : 0 ≤ A0 := by positivity
  have hc6n : 0 ≤ c6 := by positivity
  set g : ℝ → ℝ := fun u => A0 + c6 * Wd u ^ 2 with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hpt : ∀ u ∈ Icc t τ, (f₁ u * betaZ M W z 0 M.β₀ u ω + f₂ u) ^ 2 ≤ g u := by
    intro u hu
    have htu : t ≤ u := hu.1
    have hut : u - t ≤ h := by linarith [hu.2]
    have hflow := SmoothAmbEq.Gaussian.betaZ_flow M W z M.β₀ (t₀ := 0) ht0 u ω
    have hbi := SmoothAmbEq.Gaussian.eq_C_2 M W z b ht0 htu ω
    rw [hflow] at hbi
    set β_u := betaZ M W z 0 M.β₀ u ω
    have h1 : (f₁ u * β_u + f₂ u) ^ 2 ≤ 2 * K ^ 2 * β_u ^ 2 + 2 * K ^ 2 := by
      have a1 : f₁ u ^ 2 ≤ K ^ 2 := by
        have := hf₁ u; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have a2 : f₂ u ^ 2 ≤ K ^ 2 := by
        have := hf₂ u; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith [sq_nonneg (f₁ u * β_u - f₂ u), mul_le_mul_of_nonneg_right a1 (sq_nonneg β_u)]
    have h2 : β_u ^ 2 ≤ 3 * M.σ₀ ^ 4 * ((M.ζ M.T ^ 2)⁻¹ * b ^ 2 + z ^ 2 * (M.σ ^ 4)⁻¹ * h ^ 2
        + (M.σ ^ 2)⁻¹ * Wd u ^ 2) := by
      refine hbi.trans ?_
      have e1 : (M.ζ t ^ 2)⁻¹ * b ^ 2 ≤ (M.ζ M.T ^ 2)⁻¹ * b ^ 2 :=
        mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      have e2 : z ^ 2 * (M.σ ^ 4)⁻¹ * (u - t) ^ 2 ≤ z ^ 2 * (M.σ ^ 4)⁻¹ * h ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hut 2) (by positivity)
      have h3 : (0 : ℝ) ≤ 3 * M.σ₀ ^ 4 := by positivity
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2) le_rfl) h3
    have key : g u = 2 * K ^ 2 * (3 * M.σ₀ ^ 4 * ((M.ζ M.T ^ 2)⁻¹ * b ^ 2
        + z ^ 2 * (M.σ ^ 4)⁻¹ * h ^ 2 + (M.σ ^ 2)⁻¹ * Wd u ^ 2)) + 2 * K ^ 2 := by
      simp only [hg, hA0, hc6]; ring
    rw [key]
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * K ^ 2)
    linarith
  have hgint : IntervalIntegrable g volume t τ := hgc.intervalIntegrable _ _
  have hI1 : ∫ u in t..τ, (f₁ u * betaZ M W z 0 M.β₀ u ω + f₂ u) ^ 2 ≤ ∫ u in t..τ, g u := by
    by_cases hint : IntervalIntegrable (fun u => (f₁ u * betaZ M W z 0 M.β₀ u ω + f₂ u) ^ 2)
      volume t τ
    · exact intervalIntegral.integral_mono_on hτ1 hint hgint hpt
    · rw [intervalIntegral.integral_undef hint]
      exact intervalIntegral.integral_nonneg hτ1 (fun u _ => by simp only [hg]; positivity)
  have hWdi : ∀ a b' : ℝ, IntervalIntegrable (fun u => Wd u ^ 2) volume a b' := fun a b' =>
    (hWdc.pow 2).intervalIntegrable _ _
  have hgI : ∫ u in t..τ, g u = (τ - t) * A0 + c6 * ∫ u in t..τ, Wd u ^ 2 := by
    simp only [hg]
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hWdi t τ).const_mul c6),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have hWmono : ∫ u in t..τ, Wd u ^ 2 ≤ ∫ u in t..(t + h), Wd u ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hτ1 hτ2
      (Eventually.of_forall (fun u => sq_nonneg _)) (hWdi t (t + h))
  have hshift : ∫ u in t..(t + h), Wd u ^ 2 =
      ∫ u in (0 : ℝ)..h, (W (t.toNNReal + u.toNNReal) ω - W t.toNNReal ω) ^ 2 := by
    have := intervalIntegral.integral_comp_add_left (fun u => Wd u ^ 2) t (a := 0) (b := h)
    rw [add_zero] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hh] at hu
    simp only [hWd]
    rw [Real.toNNReal_add ht0 hu.1]
  have hτt : τ - t ≤ h := by linarith
  have hfin : 1 / 2 * ((τ - t) * A0 + c6 * ∫ u in t..τ, Wd u ^ 2) ≤
      1 / 2 * (h * A0 + c6 * ∫ u in (0 : ℝ)..h,
        (W (t.toNNReal + u.toNNReal) ω - W t.toNNReal ω) ^ 2) := by
    rw [← hshift]
    have := mul_le_mul_of_nonneg_left hWmono hc6n
    have := mul_le_mul_of_nonneg_right hτt hA0n
    linarith
  calc 1 / 2 * ∫ u in t..τ, (f₁ u * betaZ M W z 0 M.β₀ u ω + f₂ u) ^ 2
      ≤ 1 / 2 * ((τ - t) * A0 + c6 * ∫ u in t..τ, Wd u ^ 2) := by
        rw [← hgI]; linarith
    _ ≤ _ := hfin
    _ = _ := by simp only [hA0, hc6]; ring


lemma exp_add_le (x y : ℝ) : Real.exp (x + y) ≤ Real.exp (2 * x) / 2 + Real.exp (2 * y) / 2 := by
  have h1 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [Real.exp_add, h1, h2]
  nlinarith [sq_nonneg (Real.exp x - Real.exp y)]

theorem novikov (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z K : ℝ) (hK : 0 ≤ K) :
    ∃ h > (0 : ℝ), ∀ t ∈ Ico 0 M.T, ∀ f₁ f₂ : ℝ → ℝ, (∀ u, |f₁ u| ≤ K) → (∀ u, |f₂ u| ≤ K) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (1 / 2 *
        ∫ u in t..min (t + h) M.T, (f₁ u * betaZ M W z 0 M.β₀ u ω + f₂ u) ^ 2)) ∂P < ⊤ := by
  have hσ := M.hσ; have hσ₀ := M.hσ₀; have hT := M.hT
  have hζT := zeta_pos M hT.le
  set A1 := K ^ 2 * M.σ₀ ^ 8 * (M.ζ M.T ^ 2)⁻¹ * M.T / M.σ ^ 2 with hA1
  set A2 := K ^ 2 * M.σ₀ ^ 4 / M.σ ^ 2 with hA2
  have hA1n : 0 ≤ A1 := by positivity
  have hA2n : 0 ≤ A2 := by positivity
  set h := 1 / (1 + 24 * A1 + 24 * A2) with hh
  have hpos : 0 < h := by positivity
  have hle1 : h ≤ 1 := by rw [hh, div_le_one (by positivity)]; linarith
  have hA1h : 24 * A1 * h < 1 := by
    rw [hh, mul_one_div, div_lt_one (by positivity)]; linarith
  have hA2h : 24 * A2 * h < 1 := by
    rw [hh, mul_one_div, div_lt_one (by positivity)]; linarith
  refine ⟨h, hpos, ?_⟩
  intro t ht f₁ f₂ hf₁ hf₂
  have ht0 := ht.1
  set C0 := h * (3 * K ^ 2 * M.σ₀ ^ 4 * z ^ 2 * (M.σ ^ 4)⁻¹ * h ^ 2 + K ^ 2) with hC0
  set a := 3 * K ^ 2 * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * h with ha
  set c := 3 * K ^ 2 * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹ with hc
  set bt : Ω → ℝ := fun ω => betaZ M W z 0 M.β₀ t ω with hbt
  set D : Ω → ℝ := fun ω =>
    ∫ u in (0 : ℝ)..h, (W (t.toNNReal + u.toNNReal) ω - W t.toNNReal ω) ^ 2 with hD
  have hbound : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (1 / 2 *
        ∫ u in t..min (t + h) M.T, (f₁ u * betaZ M W z 0 M.β₀ u ω + f₂ u) ^ 2)) ≤
      ENNReal.ofReal (Real.exp C0) * (ENNReal.ofReal (Real.exp (2 * (a * bt ω ^ 2)) / 2)
        + ENNReal.ofReal (Real.exp (2 * (c * D ω)) / 2)) := by
    filter_upwards [hW.cont] with ω hω
    have hp := path_bound M W z K h hK hpos.le ht f₁ f₂ hf₁ hf₂ ω hω
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    calc Real.exp (1 / 2 * ∫ u in t..min (t + h) M.T, (f₁ u * betaZ M W z 0 M.β₀ u ω + f₂ u) ^ 2)
        ≤ Real.exp (C0 + (a * bt ω ^ 2 + c * D ω)) := by
          apply Real.exp_le_exp.2; simp only [hC0, ha, hc, hbt, hD]; linarith
      _ = Real.exp C0 * Real.exp (a * bt ω ^ 2 + c * D ω) := Real.exp_add _ _
      _ ≤ Real.exp C0 * (Real.exp (2 * (a * bt ω ^ 2)) / 2 + Real.exp (2 * (c * D ω)) / 2) :=
          mul_le_mul_of_nonneg_left (exp_add_le _ _) (Real.exp_pos _).le
  -- law of β_t
  have hlaw := SmoothAmbEq.Gaussian.betaZ_hasLaw M P W hW z M.β₀ (t := 0) (s := t) le_rfl ht0
  set v := M.ζ t ^ 2 * (t - 0) / M.σ ^ 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have hvle : v ≤ M.σ₀ ^ 4 * M.T / M.σ ^ 2 := by
    have hz := zeta_le M ht0
    have hz0 := (zeta_pos M ht0).le
    have h1 : M.ζ t ^ 2 ≤ M.σ₀ ^ 4 := by nlinarith
    rw [hv, sub_zero]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul h1 ht.2.le ht0 (by positivity)
  have hcondb : 2 * (2 * a) * ((v.toNNReal : ℝ≥0) : ℝ) < 1 := by
    rw [Real.coe_toNNReal _ hv0]
    have : 2 * (2 * a) * v ≤ 2 * (2 * a) * (M.σ₀ ^ 4 * M.T / M.σ ^ 2) :=
      mul_le_mul_of_nonneg_left hvle (by positivity)
    have e : 2 * (2 * a) * (M.σ₀ ^ 4 * M.T / M.σ ^ 2) = 12 * A1 * h := by
      simp only [ha, hA1]; field_simp; ring
    linarith
  have hC2 := (SmoothAmbEq.Gaussian.lemma_C_2 (M.ζ t * (M.β₀ / M.ζ 0 + z * (t - 0) / M.σ ^ 2))
    (2 * a) 0 v.toNNReal).1 hcondb
  have hI1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (a * bt ω ^ 2)) / 2) ∂P < ⊤ := by
    have hlc := hlaw.lintegral_comp
      (f := fun x => ENNReal.ofReal (Real.exp (2 * a * x ^ 2 + 0 * x))) (by fun_prop)
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (a * bt ω ^ 2)) / 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * a * bt ω ^ 2 + 0 * bt ω)) ∂P := by
          apply lintegral_mono; intro ω
          apply ENNReal.ofReal_le_ofReal
          have := Real.exp_pos (2 * (a * bt ω ^ 2))
          rw [show 2 * a * bt ω ^ 2 + 0 * bt ω = 2 * (a * bt ω ^ 2) by ring]; linarith
      _ = _ := hlc
      _ < ⊤ := by rw [hC2.1]; exact ENNReal.ofReal_lt_top
  have hcondW : 2 * (2 * c) * h ^ 2 < 1 := by
    have e : 2 * (2 * c) = 12 * A2 := by simp only [hc, hA2]; field_simp; ring
    rw [e]
    have : h ^ 2 ≤ h := by nlinarith
    nlinarith
  have hI2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (c * D ω)) / 2) ∂P < ⊤ := by
    have hbr := SmoothAmbEq.Gaussian.brownian_exp_moment P W hW t.toNNReal (2 * c) h (by positivity) hpos.le hcondW
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (c * D ω)) / 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * c * D ω)) ∂P := by
          apply lintegral_mono; intro ω
          apply ENNReal.ofReal_le_ofReal
          have := Real.exp_pos (2 * (c * D ω))
          rw [show 2 * c * D ω = 2 * (c * D ω) by ring]; linarith
      _ ≤ _ := hbr
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (2 * (a * bt ω ^ 2)) / 2)) P := by
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (2 * (a * x ^ 2)) / 2)) := by
      fun_prop
    exact hm.comp_aemeasurable hlaw.aemeasurable
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp C0) * (ENNReal.ofReal (Real.exp (2 * (a * bt ω ^ 2)) / 2)
        + ENNReal.ofReal (Real.exp (2 * (c * D ω)) / 2)) ∂P := lintegral_mono_ae hbound
    _ = ENNReal.ofReal (Real.exp C0) * (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (a * bt ω ^ 2)) / 2) ∂P
        + ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (c * D ω)) / 2) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_add_left' hmeas _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hI1, hI2⟩)

end Novi

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z K : ℝ) (hK : 0 ≤ K) :
    ∃ h > (0 : ℝ), ∀ t ∈ Ico 0 M.T, ∀ f₁ f₂ : ℝ → ℝ, (∀ u, |f₁ u| ≤ K) → (∀ u, |f₂ u| ≤ K) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (1 / 2 *
        ∫ u in t..min (t + h) M.T, (f₁ u * betaZ M W z 0 M.β₀ u ω + f₂ u) ^ 2)) ∂P < ⊤ :=
  Novi.novikov M P W hW z K hK
