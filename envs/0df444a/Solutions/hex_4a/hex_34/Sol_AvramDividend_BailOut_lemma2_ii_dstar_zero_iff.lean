-- Prove2me | solution 1 for AvramDividend.BailOut.lemma2_ii_dstar_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:50:55.665328+00:00
-- url     : https://prove2.me/submissions/b3ac2938-8925-4c5f-8726-01732f8e2016

import Mathlib
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_5b.hex_dd.Thm_AvramDividend_BailOut_scale_basic_facts
import Theorems.hex_c1.hex_b8.Thm_AvramDividend_Classical_chat04_scale_zero_origin_of_unbounded_variation
import Theorems.hex_16.hex_f9.Thm_AvramDividend_Classical_bv_finite_activity_scale_derivative_jump_convolution_identity
import Theorems.hex_90.hex_d3.Thm_AvramDividend_Classical_bv_scale_renewal_derivative_lower_package


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L1Aux

lemma W_intervalIntegrable (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable W volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  apply hcont.mono
  intro x hx
  rw [uIcc_of_le ht] at hx
  exact hx.1

lemma Wbar_continuousOn (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (Wbar W) (Icc 0 t) := by
  have := intervalIntegral.continuousOn_primitive_interval' (W_intervalIntegrable W hcont t ht)
    (left_mem_uIcc (a := (0:ℝ)) (b := t))
  rw [uIcc_of_le ht] at this
  exact this

lemma Wbar_hasDerivAt (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Wbar W) (W x) x := by
  have hca : ContinuousAt W x := hcont.continuousAt (Ici_mem_nhds hx)
  apply intervalIntegral.integral_hasDerivAt_right (W_intervalIntegrable W hcont x hx.le)
  · exact (hcont.mono (fun z hz => le_of_lt hz)).stronglyMeasurableAtFilter isOpen_Ioi x hx
  · exact hca

lemma lemma1_core (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y)
    (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x)
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    ∀ a y, 0 < a → y ∈ Icc 0 a → Wbar W y / Wbar W a ≤ W y / W a := by
  have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
  -- Step 1: Wbar t * W' t ≤ W t ^ 2
  have key : ∀ t, 0 < t → Wbar W t * deriv W t ≤ W t ^ 2 := by
    intro t ht
    set r := W t / deriv W t with hr
    have hφmono : MonotoneOn (fun x => W x * r - Wbar W x) (Icc 0 t) := by
      have hderφ : ∀ x ∈ Ioo 0 t,
          HasDerivAt (fun x => W x * r - Wbar W x) (deriv W x * r - W x) x := by
        intro x hx
        exact ((hWd x hx.1).mul_const r).sub (Wbar_hasDerivAt W hcont x hx.1)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · apply ContinuousOn.sub
        · exact (hcont.mono Icc_subset_Ici_self).mul continuousOn_const
        · exact Wbar_continuousOn W hcont t ht.le
      · rw [interior_Icc]
        intro x hx; exact (hderφ x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hderφ x hx).deriv]
        have h1 := hratio x t hx.1 hx.2.le
        have h2 := hd x hx.1
        have : W x = deriv W x * (W x / deriv W x) := by field_simp
        rw [this]
        have : deriv W x * (W x / deriv W x) ≤ deriv W x * r :=
          mul_le_mul_of_nonneg_left h1 h2.le
        linarith
    have := hφmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le
    simp only at this
    have hW0 : Wbar W 0 = 0 := by simp [Wbar]
    rw [hW0] at this
    have h0 : 0 ≤ W 0 * r := mul_nonneg (hnn 0) (div_pos (hpos t ht) (hd t ht)).le
    have hle : Wbar W t ≤ W t * r := by linarith
    have hdt := hd t ht
    calc Wbar W t * deriv W t ≤ W t * r * deriv W t := mul_le_mul_of_nonneg_right hle hdt.le
      _ = W t ^ 2 := by rw [hr]; field_simp
  -- Step 2: Wbar / W is monotone on (0, ∞)
  have hgmono : MonotoneOn (fun x => Wbar W x / W x) (Ioi 0) := by
    have hderg : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => Wbar W x / W x)
        ((W x * W x - Wbar W x * deriv W x) / W x ^ 2) x := by
      intro x hx
      exact (Wbar_hasDerivAt W hcont x hx).div (hWd x hx) (hpos x hx).ne'
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro x hx; exact (hderg x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro x hx; exact (hderg x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hderg x hx).deriv]
      apply div_nonneg _ (sq_nonneg _)
      have := key x hx
      nlinarith
  intro a y ha hy
  have hWa := hpos a ha
  have hWbara : 0 < Wbar W a := by
    have := key a ha
    -- Wbar W a > 0 since W > 0 on (0, a]
    unfold Wbar
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (W_intervalIntegrable W hcont a ha.le)
      (fun z hz => hpos z hz.1) ha
  rcases hy.1.lt_or_eq with hy0 | hy0
  · have := hgmono hy0 ha hy.2
    simp only at this
    rw [div_le_div_iff₀ hWbara hWa]
    rw [div_le_div_iff₀ (hpos y hy0) hWa] at this
    linarith
  · rw [← hy0]
    have : Wbar W 0 = 0 := by simp [Wbar]
    rw [this, zero_div]
    exact div_nonneg (hnn 0) hWa.le

end AvramDividend.BailOut.L1Aux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L2Aux

open AvramDividend.BailOut

lemma Wbar_nonneg (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y) (a : ℝ) (ha : 0 ≤ a) : 0 ≤ Wbar W a := by
  unfold Wbar
  exact intervalIntegral.integral_nonneg ha (fun y _ => hnn y)

lemma Zq_ge_one (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y) (a : ℝ) (ha : 0 ≤ a) :
    1 ≤ Zq q W a := by
  unfold Zq
  have := Wbar_nonneg W hnn a ha
  nlinarith

lemma dStar_eq_zero_of (q φ : ℝ) (W : ℝ → ℝ) (h : ∀ a : ℝ, 0 < a → Gfun q φ W a ≤ 0) :
    dStar q φ W = 0 := by
  have hle : ∀ a : ℝ, 0 < a → dStar q φ W ≤ ENNReal.ofReal a := fun a ha =>
    iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le (h a ha) le_rfl))
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have := hle ε (by exact_mod_cast hε)
  rw [ENNReal.ofReal_coe_nnreal] at this
  simpa using this

lemma dStar_pos_of (q φ : ℝ) (W : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ a : ℝ, 0 < a → a < δ → 0 < Gfun q φ W a) : 0 < dStar q φ W := by
  have : ENNReal.ofReal δ ≤ dStar q φ W := by
    refine le_iInf fun a => le_iInf fun ha => le_iInf fun hG => ?_
    apply ENNReal.ofReal_le_ofReal
    by_contra hlt
    push Not at hlt
    exact absurd hG (not_le.mpr (h a ha hlt))
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) this

/-- Small total jump intensity: `G ≤ 0` everywhere. -/
lemma G_nonpos (W : ℝ → ℝ) (q φ d lam : ℝ) (hq : 0 < q) (hφ : 1 < φ) (hd : 0 < d)
    (hW0 : W 0 = 1 / d) (hnn : ∀ y, 0 ≤ W y) (hcont : ContinuousOn W (Ici 0))
    (hdpos : ∀ x, 0 < x → 0 < deriv W x) (hdiff : ∀ x, 0 < x → DifferentiableAt ℝ W x)
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b)
    (hlam : (φ - 1) * (q + lam) ≤ φ * q)
    (hup : ∀ x, 0 < x → d * deriv W x ≤ (q + lam) * W x) :
    ∀ a : ℝ, 0 < a → Gfun q φ W a ≤ 0 := by
  intro a ha
  -- monotonicity of k(y) = W a * W y - W' a * Wbar y on [0, a]
  set k : ℝ → ℝ := fun y => W a * W y - deriv W a * Wbar W y with hk
  have hkmono : MonotoneOn k (Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
    · exact (continuousOn_const.mul (hcont.mono Icc_subset_Ici_self)).sub
        (continuousOn_const.mul (L1Aux.Wbar_continuousOn W hcont a ha.le))
    · rw [interior_Icc]
      intro y hy
      exact ((hdiff y hy.1).const_mul _ |>.sub
        ((L1Aux.Wbar_hasDerivAt W hcont y hy.1).differentiableAt.const_mul _)).differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have hd1 : HasDerivAt k (W a * deriv W y - deriv W a * W y) y :=
        ((hdiff y hy.1).hasDerivAt.const_mul _).sub
          ((L1Aux.Wbar_hasDerivAt W hcont y hy.1).const_mul _)
      rw [hd1.deriv]
      have hr := hratio y a hy.1 hy.2.le
      rw [div_le_div_iff₀ (hdpos y hy.1) (hdpos a ha)] at hr
      linarith
  have hk0a := hkmono (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha.le
  have hWbar0 : Wbar W 0 = 0 := by simp [Wbar]
  simp only [hk, hWbar0, mul_zero, sub_zero] at hk0a
  -- hk0a : W a * W 0 ≤ W a * W a - deriv W a * Wbar W a
  have hWa := hnn a
  have hWd := hdpos a ha
  have h1 : (φ - 1) * (d * deriv W a) ≤ (φ - 1) * ((q + lam) * W a) :=
    mul_le_mul_of_nonneg_left (hup a ha) (by linarith)
  have h2 : (φ - 1) * ((q + lam) * W a) ≤ φ * q * W a := by
    have := mul_le_mul_of_nonneg_right hlam hWa
    linarith
  have hdW0 : d * W 0 = 1 := by rw [hW0]; field_simp
  have key : d * Gfun q φ W a ≤ φ * q * d * (W a * W 0 + Wbar W a * deriv W a - W a * W a) := by
    unfold Gfun Zq
    have e : φ * q * d * (W a * W 0) = φ * q * W a := by
      calc φ * q * d * (W a * W 0) = φ * q * W a * (d * W 0) := by ring
        _ = φ * q * W a := by rw [hdW0]; ring
    nlinarith [h1, h2, e]
  have hneg : φ * q * d * (W a * W 0 + Wbar W a * deriv W a - W a * W a) ≤ 0 := by
    have : W a * W 0 + Wbar W a * deriv W a - W a * W a ≤ 0 := by linarith
    have hc : 0 ≤ φ * q * d := by positivity
    nlinarith
  have := le_trans key hneg
  by_contra hG
  push Not at hG
  have : 0 < d * Gfun q φ W a := mul_pos hd hG
  linarith

/-- Unbounded variation (`W(0) = 0`): `G > 0` near `0`. -/
lemma G_pos_ubv (W : ℝ → ℝ) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (hW0 : W 0 = 0) (hnn : ∀ y, 0 ≤ W y) (hcont : ContinuousOn W (Ici 0))
    (hdpos : ∀ x, 0 < x → 0 < deriv W x) (hpos : ∀ x, 0 < x → 0 < W x)
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 0 < a → a < δ → 0 < Gfun q φ W a := by
  set c : ℝ := W 1 / deriv W 1 with hc
  have hc0 : 0 < c := div_pos (hpos 1 one_pos) (hdpos 1 one_pos)
  set ε : ℝ := (φ - 1) / (φ * q * c) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.continuousWithinAt_iff.mp (hcont 0 (Set.mem_Ici.mpr (le_refl (0:ℝ)))) ε hε0
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun a ha haδ => ?_⟩
  have haδ₁ : a < δ₁ := lt_of_lt_of_le haδ (min_le_left _ _)
  have ha1 : a ≤ 1 := le_of_lt (lt_of_lt_of_le haδ (min_le_right _ _))
  have hWa : W a < ε := by
    have := hδ₁b (show a ∈ Ici (0:ℝ) from ha.le) (by rw [Real.dist_eq, sub_zero, abs_of_pos ha]; exact haδ₁)
    rw [hW0, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hd := hdpos a ha
  have hr : W a / deriv W a ≤ c := hratio a 1 ha ha1
  have hWle : W a ≤ c * deriv W a := by
    rw [div_le_iff₀ hd] at hr; linarith
  have hZ := Zq_ge_one q hq W hnn a ha.le
  unfold Gfun
  have hεc : φ * q * c * ε = φ - 1 := by
    rw [hε]; field_simp
  have h1 : φ * q * W a * W a ≤ φ * q * W a * (c * deriv W a) :=
    mul_le_mul_of_nonneg_left hWle (by have := hnn a; positivity)
  have h2 : φ * q * W a * c < φ - 1 := by
    have : φ * q * c * W a < φ * q * c * ε := mul_lt_mul_of_pos_left hWa (by positivity)
    linarith
  have h3 : (φ - 1) * deriv W a ≤ (φ * Zq q W a - 1) * deriv W a :=
    mul_le_mul_of_nonneg_right (by nlinarith) hd.le
  have h4 : φ * q * W a * c * deriv W a < (φ - 1) * deriv W a := mul_lt_mul_of_pos_right h2 hd
  nlinarith

/-- Bounded variation with large jump intensity: `G > 0` near `0`. -/
lemma G_pos_bv (W : ℝ → ℝ) (q φ d μ₀ x₀ : ℝ) (hq : 0 < q) (hφ : 1 < φ) (hd : 0 < d)
    (hW0 : W 0 = 1 / d) (hnn : ∀ y, 0 ≤ W y) (hcont : ContinuousOn W (Ici 0))
    (hdpos : ∀ x, 0 < x → 0 < deriv W x) (hμ : q < (φ - 1) * μ₀) (hx₀ : 0 < x₀)
    (hlow : ∀ x, 0 < x → x ≤ x₀ → q * W x + μ₀ * W 0 ≤ d * deriv W x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 0 < a → a < δ → 0 < Gfun q φ W a := by
  set f : ℝ → ℝ := fun x => (φ - 1) * (q * W x + μ₀ * W 0) / d - φ * q * W x ^ 2 with hf
  have hf0 : 0 < f 0 := by
    simp only [hf, hW0]
    have : (φ - 1) * (q * (1 / d) + μ₀ * (1 / d)) / d - φ * q * (1 / d) ^ 2
        = ((φ - 1) * μ₀ - q) / d ^ 2 := by field_simp; ring
    rw [this]; apply div_pos (by linarith) (by positivity)
  have hfc : ContinuousWithinAt f (Ici 0) 0 := by
    have hW := hcont 0 (Set.mem_Ici.mpr (le_refl (0:ℝ)))
    simp only [hf]
    exact ((continuousWithinAt_const.mul ((continuousWithinAt_const.mul hW).add
      continuousWithinAt_const)).div_const _).sub (continuousWithinAt_const.mul (hW.pow 2))
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.continuousWithinAt_iff.mp hfc (f 0) hf0
  refine ⟨min δ₁ x₀, lt_min hδ₁ hx₀, fun a ha haδ => ?_⟩
  have haδ₁ : a < δ₁ := lt_of_lt_of_le haδ (min_le_left _ _)
  have hax : a ≤ x₀ := le_of_lt (lt_of_lt_of_le haδ (min_le_right _ _))
  have hfa : 0 < f a := by
    have := hδ₁b (show a ∈ Ici (0:ℝ) from ha.le) (by rw [Real.dist_eq, sub_zero, abs_of_pos ha]; exact haδ₁)
    rw [Real.dist_eq] at this
    have := neg_abs_le (f a - f 0)
    linarith
  have hdW := hdpos a ha
  have hZ := Zq_ge_one q hq W hnn a ha.le
  have hl := hlow a ha hax
  have h1 : (φ - 1) * (q * W a + μ₀ * W 0) / d ≤ (φ - 1) * deriv W a := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ φ - 1 by linarith)
    linarith
  have h3 : (φ - 1) * deriv W a ≤ (φ * Zq q W a - 1) * deriv W a :=
    mul_le_mul_of_nonneg_right (by nlinarith) hdW.le
  unfold Gfun
  simp only [hf] at hfa
  linarith

lemma levy_tail_finite (ν : Measure ℝ) (h : ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂ν < ∞)
    (x : ℝ) (hx : 0 < x) : ν (Iio (-x)) < ⊤ := by
  set c : ℝ≥0∞ := ENNReal.ofReal (min 1 (x ^ 2)) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; apply (ENNReal.ofReal_pos.mpr _).ne'
    exact lt_min one_pos (by positivity)
  have hsub : Iio (-x) ⊆ {y | c ≤ ENNReal.ofReal (min 1 (y ^ 2))} := by
    intro y hy
    show c ≤ _
    apply ENNReal.ofReal_le_ofReal
    apply min_le_min le_rfl
    have : x < -y := by simp only [mem_Iio] at hy; linarith
    nlinarith
  have hmeas : AEMeasurable (fun y : ℝ => ENNReal.ofReal (min 1 (y ^ 2))) ν := by
    apply Measurable.aemeasurable
    exact ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_id.pow_const 2))
  calc ν (Iio (-x)) ≤ ν {y | c ≤ ENNReal.ofReal (min 1 (y ^ 2))} := measure_mono hsub
    _ ≤ (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂ν) / c := meas_ge_le_lintegral_div hmeas hc0 ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.div_lt_top h.ne hc0

end AvramDividend.BailOut.L2Aux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L2Aux

open AvramDividend.BailOut

theorem lemma2_ii_core {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    (Lv.triplet.σ = 0 ∧ Lv.triplet.ν (Set.Iio 0) ≤ ENNReal.ofReal (q / (φ - 1)) →
        dStar q φ W = 0) ∧
      (¬ (Lv.triplet.σ = 0 ∧ Lv.triplet.ν (Set.Iio 0) ≤ ENNReal.ofReal (q / (φ - 1))) →
        0 < dStar q φ W) := by
  obtain ⟨L, -, hσ, hν, -, -, hBViff, -, hSt, -, -, -, hSc⟩ := classical_bridge Lv
  have hLs := hSt hL
  have hLW := hSc q W hq.le hW
  obtain ⟨hpos, hdpos, hdiff, -, hratio⟩ := scale_basic_facts Lv hL hq hW
  have hnn : ∀ y, 0 ≤ W y := hW.2.1
  have hcont : ContinuousOn W (Ici 0) := hW.2.2.1
  have hφ1 : 0 < φ - 1 := by linarith
  -- drift positive under bounded variation
  have hdrift : L.BoundedVariation → 0 < L.drift := by
    intro hBV
    by_contra h
    push Not at h
    exact hLs.1 ⟨hBV, Or.inl h⟩
  constructor
  · rintro ⟨hσ0, hνle⟩
    have hfin : Lv.triplet.ν (Iio 0) < ⊤ := lt_of_le_of_lt hνle ENNReal.ofReal_lt_top
    have hBVv : Lv.triplet.BoundedVariation := by
      refine ⟨hσ0, ?_⟩
      calc ∫⁻ y in Set.Ioo (-1 : ℝ) 0, ‖y‖ₑ ∂Lv.triplet.ν
          ≤ ∫⁻ _y in Set.Ioo (-1 : ℝ) 0, 1 ∂Lv.triplet.ν := by
            apply setLIntegral_mono' measurableSet_Ioo
            intro y hy
            rw [Real.enorm_eq_ofReal_abs]
            apply ENNReal.ofReal_le_one.mpr
            rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
        _ = Lv.triplet.ν (Set.Ioo (-1 : ℝ) 0) := by rw [setLIntegral_const, one_mul]
        _ ≤ Lv.triplet.ν (Iio 0) := measure_mono Set.Ioo_subset_Iio_self
        _ < ⊤ := hfin
    have hBV : L.BoundedVariation := hBViff.2 hBVv
    have hLfin : L.ν (Iio 0) < ⊤ := by rw [hν]; exact hfin
    have hd := hdrift hBV
    have hW0 := (AvramDividend.Classical.bv_scale_renewal_derivative_lower_package L hLs q hq W hLW hBV).1
    have hconv := AvramDividend.Classical.bv_finite_activity_scale_derivative_jump_convolution_identity
      L hLs q hq W hLW hBV hLfin
    have hup : ∀ x, 0 < x → L.drift * deriv W x ≤ (q + (L.ν (Iio 0)).toReal) * W x := by
      intro x hx
      rw [hconv x hx]
      have : 0 ≤ ∫ y in Iio (0 : ℝ), W (x + y) ∂L.ν := integral_nonneg (fun y => hnn _)
      linarith
    have hlamle : (L.ν (Iio 0)).toReal ≤ q / (φ - 1) := by
      rw [hν]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hq.le hφ1.le) hνle
    have hlam : (φ - 1) * (q + (L.ν (Iio 0)).toReal) ≤ φ * q := by
      have := mul_le_mul_of_nonneg_left hlamle hφ1.le
      rw [mul_div_cancel₀ _ hφ1.ne'] at this
      nlinarith
    exact dStar_eq_zero_of q φ W (G_nonpos W q φ L.drift _ hq hφ hd hW0 hnn hcont hdpos hdiff
      hratio hlam hup)
  · intro hnot
    by_cases hBVv : Lv.triplet.BoundedVariation
    · have hBV : L.BoundedVariation := hBViff.2 hBVv
      have hd := hdrift hBV
      obtain ⟨hW0, hlowp⟩ :=
        AvramDividend.Classical.bv_scale_renewal_derivative_lower_package L hLs q hq W hLW hBV
      have hgt : ENNReal.ofReal (q / (φ - 1)) < Lv.triplet.ν (Iio 0) := by
        by_contra h
        push Not at h
        exact hnot ⟨hBVv.1, h⟩
      -- approximate Iio 0 from inside
      set s : ℕ → Set ℝ := fun n => Iio (-(1 / ((n : ℝ) + 1))) with hs
      have hmono : Monotone s := by
        intro m n hmn
        simp only [hs]
        apply Set.Iio_subset_Iio
        have h1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
        have h2 : (m:ℝ) + 1 ≤ (n:ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
        have := one_div_le_one_div_of_le h1 h2
        linarith
      have hU : (⋃ n, s n) = Iio 0 := by
        ext y
        simp only [hs, Set.mem_iUnion, Set.mem_Iio]
        constructor
        · rintro ⟨n, hn⟩
          have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
          linarith
        · intro hy
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -y by linarith)
          exact ⟨n, by linarith⟩
      have ht := tendsto_measure_iUnion_atTop (μ := Lv.triplet.ν) hmono
      rw [hU] at ht
      obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hgt)).exists
      set x₀ : ℝ := 1 / ((n : ℝ) + 1) with hx₀
      have hx₀pos : 0 < x₀ := by positivity
      have hfinx : ∀ x : ℝ, 0 < x → Lv.triplet.ν (Iio (-x)) < ⊤ :=
        fun x hx => levy_tail_finite _ Lv.triplet.ν_levy x hx
      set μ₀ : ℝ := (Lv.triplet.ν (Iio (-x₀))).toReal with hμ₀
      have hμ : q / (φ - 1) < μ₀ := by
        rw [hμ₀]
        have := (ENNReal.ofReal_lt_iff_lt_toReal (div_nonneg hq.le hφ1.le) (hfinx x₀ hx₀pos).ne).mp
        exact this hn
      have hμ' : q < (φ - 1) * μ₀ := by
        rw [div_lt_iff₀ hφ1] at hμ; linarith
      have hlow : ∀ x, 0 < x → x ≤ x₀ → q * W x + μ₀ * W 0 ≤ L.drift * deriv W x := by
        intro x hx hxx
        obtain ⟨R, hR, hEq⟩ := hlowp x hx
        have hmon : μ₀ ≤ (L.ν (Iio (-x))).toReal := by
          rw [hν, hμ₀]
          apply ENNReal.toReal_mono (hfinx x hx).ne
          apply measure_mono
          apply Set.Iio_subset_Iio
          linarith
        have hW0nn : 0 ≤ W 0 := hnn 0
        have := mul_le_mul_of_nonneg_right hmon hW0nn
        linarith
      obtain ⟨δ, hδ, hG⟩ := G_pos_bv W q φ L.drift μ₀ x₀ hq hφ hd hW0 hnn hcont hdpos hμ'
        hx₀pos hlow
      exact dStar_pos_of q φ W δ hδ hG
    · have hBV : ¬ L.BoundedVariation := fun h => hBVv (hBViff.1 h)
      have hW0 := AvramDividend.Classical.chat04_scale_zero_origin_of_unbounded_variation L hBV q hq W hLW
      obtain ⟨δ, hδ, hG⟩ := G_pos_ubv W q φ hq hφ hW0 hnn hcont hdpos hpos hratio
      exact dStar_pos_of q φ W δ hδ hG

end AvramDividend.BailOut.L2Aux


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {𝓕 : MeasureTheory.Filtration NNReal mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    (Lv.triplet.σ = 0 ∧ Lv.triplet.ν (Set.Iio 0) ≤ ENNReal.ofReal (q / (φ - 1)) →
        AvramDividend.BailOut.dStar q φ W = 0) ∧
      (¬ (Lv.triplet.σ = 0 ∧ Lv.triplet.ν (Set.Iio 0) ≤ ENNReal.ofReal (q / (φ - 1))) →
        0 < AvramDividend.BailOut.dStar q φ W) :=
  AvramDividend.BailOut.L2Aux.lemma2_ii_core Lv hL hq hφ hW

