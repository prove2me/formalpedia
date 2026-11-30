-- Prove2me | solution 1 for AvramDividend.BailOut.lemma5_generator_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:41:47.208239+00:00
-- url     : https://prove2.me/submissions/0a240b30-eaa8-4db1-b596-04681a011a48

import Mathlib
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Theorems.hex_5b.hex_dd.Thm_AvramDividend_BailOut_scale_basic_facts
import Theorems.hex_6f.hex_43.Thm_AvramDividend_BailOut_dStar_finite
import Theorems.hex_dc.hex_38.Thm_AvramDividend_BailOut_VP_Zq_harmonic
import Theorems.hex_e6.hex_b6.Thm_AvramDividend_BailOut_VP_Zbar_harmonic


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

namespace AvramDividend.BailOut.SCalc

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux

lemma Zq_hasDerivAt (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Zq q W) (q * W x) x := by
  unfold Zq
  exact ((Wbar_hasDerivAt W hcont x hx).const_mul q).const_add 1

lemma Zq_continuousOn (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (Zq q W) (Icc 0 t) := by
  unfold Zq
  exact continuousOn_const.add (continuousOn_const.mul (Wbar_continuousOn W hcont t ht))

lemma Zbar_hasDerivAt (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Zbar q W) (Zq q W x) x := by
  unfold Zbar
  have hii : IntervalIntegrable (Zq q W) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.le]; exact Zq_continuousOn q W hcont x hx.le
  have hcOn : ContinuousOn (Zq q W) (Ioi 0) := fun z hz =>
    (Zq_hasDerivAt q W hcont z hz).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hii
    (hcOn.stronglyMeasurableAtFilter isOpen_Ioi x hx) (Zq_hasDerivAt q W hcont x hx).continuousAt

/-- For `0 < y < d*`, `G(y) > 0`. -/
lemma Gfun_pos_below (q φ : ℝ) (W : ℝ → ℝ) (y : ℝ) (hy : 0 < y)
    (hlt : ENNReal.ofReal y < dStar q φ W) : 0 < Gfun q φ W y := by
  by_contra h
  push Not at h
  have : dStar q φ W ≤ ENNReal.ofReal y := by
    unfold dStar
    exact iInf₂_le_of_le y hy (iInf_le_of_le h le_rfl)
  exact absurd hlt (not_lt.2 this)

/-- `G` is continuous at every `a > 0` given continuity of `W'` on `(0,∞)`. -/
lemma Gfun_continuousAt (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (a : ℝ) (ha : 0 < a) :
    ContinuousAt (Gfun q φ W) a := by
  unfold Gfun
  have h1 : ContinuousAt (Zq q W) a := (Zq_hasDerivAt q W hcont a ha).continuousAt
  have h2 : ContinuousAt (deriv W) a := hdc.continuousAt (Ioi_mem_nhds ha)
  have h3 : ContinuousAt W a := hcont.continuousAt (Ici_mem_nhds ha)
  exact ((continuousAt_const.mul h1).sub continuousAt_const).mul h2 |>.sub
    (continuousAt_const.mul (h3.pow 2))

/-- If `0 < d* < ∞` then `G(d*) ≥ 0`. -/
lemma Gfun_dStar_nonneg (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (hfin : dStar q φ W ≠ ⊤)
    (hpos : 0 < (dStar q φ W).toReal) : 0 ≤ Gfun q φ W (dStar q φ W).toReal := by
  set a := (dStar q φ W).toReal with ha
  have hc := (Gfun_continuousAt q φ W hcont hdc a hpos).continuousWithinAt (s := Iio a)
  have hev : ∀ᶠ y in 𝓝[<] a, 0 < Gfun q φ W y := by
    filter_upwards [Ioo_mem_nhdsLT hpos] with y hy
    apply Gfun_pos_below q φ W y hy.1
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hy.2
  exact ge_of_tendsto hc (hev.mono fun y hy => hy.le)

end AvramDividend.BailOut.SCalc



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.SCalc

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Derivative of the candidate `v̄_a` (for `a > 0`, `W(a) > 0`). -/
lemma vbar_hasDerivAt (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (a : ℝ) (ha : 0 < a) (hWa : 0 < W a) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (vbar Lv q φ W a)
      (if x ≤ a then φ * Zq q W x + q * W x * ((1 - φ * Zq q W a) / (q * W a)) else 1) x := by
  set K := (1 - φ * Zq q W a) / (q * W a) with hK
  set g1 : ℝ → ℝ := fun x => φ * (Zbar q W x + Lv.psiDerivZero / q) + Zq q W x * K with hg1
  set g2 : ℝ → ℝ := fun x => x - a + g1 a with hg2
  have hf1 : ∀ x, x ≤ a → vbar Lv q φ W a x = g1 x := fun x hx => by
    simp only [vbar, if_pos hx, hg1, hK]
  have hf2 : ∀ x, a ≤ x → vbar Lv q φ W a x = g2 x := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · simp only [vbar, if_neg (not_le.2 h), hg2, hg1, hK]
    · subst h; simp only [vbar, le_refl, if_true, hg2, hg1, hK]; ring
  have hd1 : ∀ x, 0 < x → HasDerivAt g1 (φ * Zq q W x + q * W x * K) x := fun x hx => by
    have := (((Zbar_hasDerivAt q W hcont x hx).add_const (Lv.psiDerivZero / q)).const_mul φ).add
      ((Zq_hasDerivAt q W hcont x hx).mul_const K)
    exact this
  have hd2 : ∀ x, HasDerivAt g2 1 x := fun x => by
    simpa [hg2] using ((hasDerivAt_id x).sub_const a).add_const (g1 a)
  rcases lt_trichotomy x a with hxa | hxa | hxa
  · rw [if_pos hxa.le]
    apply (hd1 x hx).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hxa] with y hy using hf1 y (le_of_lt hy)
  · subst hxa
    rw [if_pos le_rfl]
    have h1 : φ * Zq q W x + q * W x * K = 1 := by
      rw [hK]; field_simp; ring
    rw [h1]
    have hl : HasDerivWithinAt (vbar Lv q φ W x) 1 (Iic x) x := by
      have := (hd1 x hx).hasDerivWithinAt (s := Iic x)
      rw [h1] at this
      exact this.congr (fun y hy => hf1 y hy) (hf1 x le_rfl)
    have hr : HasDerivWithinAt (vbar Lv q φ W x) 1 (Ici x) x :=
      (hd2 x).hasDerivWithinAt.congr (fun y hy => hf2 y hy) (hf2 x le_rfl)
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [if_neg (not_le.2 hxa)]
    apply (hd2 x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hxa] with y hy using hf2 y (le_of_lt hy)

/-- Analytic core of Lemma 3(iv). -/
lemma vbar_concave_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    ConcaveOn ℝ (Ioi 0) (vbar Lv q φ W (dStar q φ W).toReal) := by
  set a := (dStar q φ W).toReal with ha_def
  rcases (ENNReal.toReal_nonneg (a := dStar q φ W)).lt_or_eq with ha | ha
  · -- 0 < a: then d* is finite
    have hfin : dStar q φ W ≠ ⊤ := by
      intro h; rw [h, ENNReal.toReal_top] at ha; exact lt_irrefl _ ha
    have hG := Gfun_dStar_nonneg q φ W hcont hdc hfin ha
    rw [← ha_def] at hG ha
    have hWa := hpos a ha
    have hWda := hd a ha
    set K := (1 - φ * Zq q W a) / (q * W a) with hK
    set D : ℝ → ℝ := fun x => if x ≤ a then φ * Zq q W x + q * W x * K else 1 with hD
    have hder : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (vbar Lv q φ W a) (D x) x := fun x hx =>
      vbar_hasDerivAt Lv q φ hq W hcont a ha hWa x hx
    have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
      (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
    -- D antitone on (0, a]
    have hanti1 : AntitoneOn (fun x => φ * Zq q W x + q * W x * K) (Ioc 0 a) := by
      have hd1 : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => φ * Zq q W x + q * W x * K)
          (φ * (q * W x) + q * deriv W x * K) x := fun x hx => by
        have := ((Zq_hasDerivAt q W hcont x hx).const_mul φ).add
          (((hWd x hx).const_mul q).mul_const K)
        exact this
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 a)
      · intro x hx; exact (hd1 x hx.1).continuousAt.continuousWithinAt
      · rw [interior_Ioc]; intro x hx
        exact (hd1 x hx.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]; intro x hx
        rw [(hd1 x hx.1).deriv]
        have hWx := hpos x hx.1
        have hWdx := hd x hx.1
        have hr := hratio x a hx.1 hx.2.le
        rw [div_le_div_iff₀ hWdx hWda] at hr
        -- G(a) ≥ 0 : (φ Z(a) - 1) W'(a) ≥ φ q W(a)^2
        unfold Gfun at hG
        have hqK : q * K = (1 - φ * Zq q W a) / W a := by
          rw [hK]; field_simp
        have e : φ * (q * W x) + q * deriv W x * K
            = (φ * q * W x * W a - (φ * Zq q W a - 1) * deriv W x) / W a := by
          rw [show q * deriv W x * K = deriv W x * (q * K) by ring, hqK]
          field_simp; ring
        rw [e]
        apply div_nonpos_of_nonpos_of_nonneg _ hWa.le
        -- φ q W x W a * W'a ≤ φ q W a^2 W'x ≤ (φZa-1) W'a W'x
        have h1 : φ * q * W x * W a * deriv W a ≤ φ * q * W a ^ 2 * deriv W x := by
          have := mul_le_mul_of_nonneg_left hr (show 0 ≤ φ * q * W a by positivity)
          nlinarith
        have h2 : φ * q * W a ^ 2 * deriv W x ≤ (φ * Zq q W a - 1) * deriv W a * deriv W x :=
          mul_le_mul_of_nonneg_right (by linarith) hWdx.le
        have h3 : (φ * q * W x * W a - (φ * Zq q W a - 1) * deriv W x) * deriv W a ≤ 0 := by
          nlinarith
        by_contra hc
        push Not at hc
        have := mul_pos hc hWda
        linarith
    have hDa : φ * Zq q W a + q * W a * K = 1 := by rw [hK]; field_simp; ring
    have hanti : AntitoneOn D (Ioi 0) := by
      intro x hx y hy hxy
      simp only [hD]
      by_cases hya : y ≤ a
      · rw [if_pos hya, if_pos (hxy.trans hya)]
        exact hanti1 ⟨hx, hxy.trans hya⟩ ⟨hy, hya⟩ hxy
      · rw [if_neg hya]
        by_cases hxa : x ≤ a
        · rw [if_pos hxa, ← hDa]
          exact hanti1 ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa
        · rw [if_neg hxa]
    apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    · intro x hx; exact (hder x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro x hx; exact (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx y hy hxy
      rw [(hder x hx).deriv, (hder y hy).deriv]
      exact hanti hx hy hxy
  · -- a = 0: v̄_0 is affine on (0, ∞)
    have ha0 : a = 0 := by rw [ha_def]; exact ha.symm
    rw [ha0]
    refine ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
    have hx' : ¬ x ≤ 0 := not_le.2 hx
    have hy' : ¬ y ≤ 0 := not_le.2 hy
    have hxy : ¬ s * x + t * y ≤ 0 := not_le.2 ((convex_Ioi (0:ℝ)) hx hy hs ht hst)
    simp only [smul_eq_mul]
    simp only [vbar, if_neg hx', if_neg hy', if_neg hxy]
    apply le_of_eq
    have : t = 1 - s := by linarith
    subst this; ring

end AvramDividend.BailOut.SCalc



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VPAux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma W_ii (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (a b : ℝ) : IntervalIntegrable W volume a b := by
  have h0 : ∀ t, IntervalIntegrable W volume 0 t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · exact W_intervalIntegrable W hcont t ht
    · rw [intervalIntegrable_iff, uIoc_of_ge ht.le]
      have h1 : IntegrableOn W (Ioo t 0) volume :=
        (integrableOn_zero).congr_fun (fun y hy => (hneg y hy.2).symm) measurableSet_Ioo
      have h2 : IntegrableOn W {0} volume := by
        rw [integrableOn_singleton_iff]; right; simp
      rw [← Ioo_union_right ht]
      exact h1.union h2
  exact (h0 a).symm.trans (h0 b)

lemma Wbar_nonpos (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Wbar W y = 0 := by
  unfold Wbar
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0:ℝ) y → W x = (fun _ => (0:ℝ)) x := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with x hx hmem
    rw [uIoc_of_ge hy] at hmem
    have hx0 : x ≠ 0 := hx
    exact hneg x (lt_of_le_of_ne hmem.2 hx0)
  rw [intervalIntegral.integral_congr_ae h]
  simp

lemma Zq_nonpos (q : ℝ) (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Zq q W y = 1 := by
  unfold Zq; rw [Wbar_nonpos W hneg y hy]; ring

lemma Zbar_nonpos (q : ℝ) (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Zbar q W y = y := by
  unfold Zbar
  have : Set.EqOn (Zq q W) (fun _ => (1:ℝ)) (uIcc 0 y) := by
    intro x hx
    rw [uIcc_of_ge hy] at hx
    exact Zq_nonpos q W hneg x hx.2
  rw [intervalIntegral.integral_congr this]
  simp

lemma Wbar_continuous (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Wbar W) :=
  intervalIntegral.continuous_primitive (W_ii W hcont hneg) 0

lemma Zq_continuous (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Zq q W) := by
  unfold Zq
  exact continuous_const.add (continuous_const.mul (Wbar_continuous W hcont hneg))

lemma Zbar_hasDerivAt' (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) (x : ℝ) : HasDerivAt (Zbar q W) (Zq q W x) x :=
  ((Zq_continuous q W hcont hneg).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma Zbar_continuous (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Zbar q W) :=
  continuous_iff_continuousAt.2 fun x => (Zbar_hasDerivAt' q W hcont hneg x).continuousAt

lemma Wbar_nonneg (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ Wbar W y := by
  unfold Wbar
  exact intervalIntegral.integral_nonneg hy (fun x _ => hnn x)

/-- `G(d*) = 0` when `0 < d* < ∞`. -/
lemma Gfun_dStar_eq_zero (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (hfin : dStar q φ W ≠ ⊤)
    (hpos : 0 < (dStar q φ W).toReal) : Gfun q φ W (dStar q φ W).toReal = 0 := by
  set a := (dStar q φ W).toReal with ha
  refine le_antisymm ?_ (Gfun_dStar_nonneg q φ W hcont hdc hfin hpos)
  by_contra hG
  push Not at hG
  have hc := Gfun_continuousAt q φ W hcont hdc a hpos
  have hev : ∀ᶠ y in 𝓝 a, 0 < Gfun q φ W y := hc.eventually (lt_mem_nhds hG)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hev
  have hlt : dStar q φ W < ENNReal.ofReal (a + δ) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ha]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hd : dStar q φ W = ⨅ (y : ℝ) (_ : 0 < y) (_ : Gfun q φ W y ≤ 0), ENNReal.ofReal y := rfl
  rw [hd] at hlt
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hy0, hy'⟩ := iInf_lt_iff.1 hy
  obtain ⟨hGy, hy''⟩ := iInf_lt_iff.1 hy'
  have hya : a ≤ y := by
    have : dStar q φ W ≤ ENNReal.ofReal y := by
      unfold dStar; exact iInf₂_le_of_le y hy0 (iInf_le_of_le hGy le_rfl)
    rw [ha]
    exact ENNReal.toReal_le_of_le_ofReal hy0.le this
  have hyd : y < a + δ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hy''
  have : dist y a < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  exact absurd hGy (not_le.2 (hδb this))

/-- The first four properties of `vbar_dstar_props`. -/
theorem vbar_props_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (hnn : ∀ y, 0 ≤ W y) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    Continuous (vbar Lv q φ W (dStar q φ W).toReal) ∧
      (∀ x : ℝ, x ≤ 0 → vbar Lv q φ W (dStar q φ W).toReal x =
        vbar Lv q φ W (dStar q φ W).toReal 0 + φ * x) ∧
      ContDiffOn ℝ 2 (vbar Lv q φ W (dStar q φ W).toReal) (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 1 ≤ deriv (vbar Lv q φ W (dStar q φ W).toReal) x ∧
        deriv (vbar Lv q φ W (dStar q φ W).toReal) x ≤ φ) := by
  have hconc := vbar_concave_core Lv q φ hq hφ W hcont hpos hd hdc hratio
  set a := (dStar q φ W).toReal with ha_def
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hZqc := Zq_continuous q W hcont hneg
  have hZbc := Zbar_continuous q W hcont hneg
  -- continuity
  have hC : Continuous (vbar Lv q φ W a) := by
    unfold vbar
    apply Continuous.if_le
    · exact (continuous_const.mul (hZbc.add continuous_const)).add
        (hZqc.mul continuous_const)
    · exact (continuous_id.sub continuous_const).add continuous_const
    · exact continuous_id
    · exact continuous_const
    · intro x hx; rw [hx]; ring
  -- linear part
  have hlin : ∀ x : ℝ, x ≤ 0 → vbar Lv q φ W a x = vbar Lv q φ W a 0 + φ * x := by
    intro x hx
    have hxa : x ≤ a := hx.trans ha0
    simp only [vbar, if_pos hxa, if_pos ha0, Zbar_nonpos q W hneg x hx,
      Zq_nonpos q W hneg x hx, Zbar_nonpos q W hneg 0 le_rfl, Zq_nonpos q W hneg 0 le_rfl]
    ring
  refine ⟨hC, hlin, ?_⟩
  rcases ha0.lt_or_eq with ha | ha
  · -- case a > 0
    have hfin : dStar q φ W ≠ ⊤ := by
      intro h; rw [ha_def, h, ENNReal.toReal_top] at ha; exact lt_irrefl _ ha
    have hG : Gfun q φ W a = 0 := Gfun_dStar_eq_zero q φ W hcont hdc hfin ha
    have hWa := hpos a ha
    set K := (1 - φ * Zq q W a) / (q * W a) with hK
    set D : ℝ → ℝ := fun x => if x ≤ a then φ * Zq q W x + q * W x * K else 1 with hD
    have hder : ∀ x, 0 < x → HasDerivAt (vbar Lv q φ W a) (D x) x := fun x hx =>
      vbar_hasDerivAt Lv q φ hq W hcont a ha hWa x hx
    have hdv : ∀ x, 0 < x → deriv (vbar Lv q φ W a) x = D x := fun x hx => (hder x hx).deriv
    have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
      (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
    have hDa : φ * Zq q W a + q * W a * K = 1 := by rw [hK]; field_simp; ring
    set g : ℝ → ℝ := fun x => φ * Zq q W x + q * W x * K with hg
    set e : ℝ → ℝ := fun x => φ * (q * W x) + q * deriv W x * K with he
    have hgd : ∀ x, 0 < x → HasDerivAt g (e x) x := fun x hx => by
      have := ((Zq_hasDerivAt q W hcont x hx).const_mul φ).add
        (((hWd x hx).const_mul q).mul_const K)
      exact this
    have hea : e a = 0 := by
      have h1 : e a = -(Gfun q φ W a) / W a := by
        simp only [he, Gfun, hK]; field_simp; ring
      rw [h1, hG]; simp
    set E : ℝ → ℝ := fun x => if x ≤ a then e x else 0 with hE
    have hDE : ∀ x, 0 < x → HasDerivAt D (E x) x := by
      intro x hx
      rcases lt_trichotomy x a with hxa | hxa | hxa
      · simp only [hE, if_pos hxa.le]
        apply (hgd x hx).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hxa] with y hy
        simp only [hD, hg, if_pos (Set.mem_Iio.1 hy).le]
      · rw [hxa] at hx ⊢
        simp only [hE, if_pos le_rfl, hea]
        have hl : HasDerivWithinAt D 0 (Iic a) a := by
          have := (hgd a hx).hasDerivWithinAt (s := Iic a)
          rw [hea] at this
          exact this.congr (fun y hy => by simp only [hD, hg, if_pos (show y ≤ a from hy)])
            (by simp only [hD, hg, if_pos le_rfl])
        have hr : HasDerivWithinAt D 0 (Ici a) a := by
          have := (hasDerivAt_const a (1:ℝ)).hasDerivWithinAt (s := Ici a)
          refine this.congr (fun y hy => ?_) ?_
          · rcases (show a ≤ y from hy).lt_or_eq with h | h
            · simp only [hD, if_neg (not_le.2 h)]
            · subst h; simp only [hD, if_pos le_rfl]; exact hDa
          · simp only [hD, if_pos le_rfl]; exact hDa
        have := hl.union hr
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
      · simp only [hE, if_neg (not_le.2 hxa)]
        apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hxa] with y hy
        simp only [hD, if_neg (not_le.2 (Set.mem_Ioi.1 hy))]
    have hec : ∀ x, 0 < x → ContinuousAt e x := fun x hx => by
      have h1 : ContinuousAt W x := hcont.continuousAt (Ici_mem_nhds hx)
      have h2 : ContinuousAt (deriv W) x := hdc.continuousAt (Ioi_mem_nhds hx)
      simp only [he]
      exact (continuousAt_const.mul (continuousAt_const.mul h1)).add
        ((continuousAt_const.mul h2).mul continuousAt_const)
    have hEc : ContinuousOn E (Ioi 0) := by
      intro x hx
      apply ContinuousAt.continuousWithinAt
      have hx' : 0 < x := hx
      rcases lt_trichotomy x a with hxa | hxa | hxa
      · apply (hec x hx').congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hxa] with y hy
        simp only [hE, he, if_pos (Set.mem_Iio.1 hy).le]
      · rw [hxa] at hx' ⊢
        have hl : ContinuousWithinAt E (Iic a) a := by
          have := (hec a hx').continuousWithinAt (s := Iic a)
          exact this.congr (fun y hy => by simp only [hE, he, if_pos (show y ≤ a from hy)])
            (by simp only [hE, he, if_pos le_rfl])
        have hr : ContinuousWithinAt E (Ici a) a := by
          have := (continuousAt_const (x := a) (y := (0:ℝ))).continuousWithinAt (s := Ici a)
          refine this.congr (fun y hy => ?_) ?_
          · rcases (show a ≤ y from hy).lt_or_eq with h | h
            · simp only [hE, if_neg (not_le.2 h)]
            · subst h; simp only [hE, if_pos le_rfl, hea]
          · simp only [hE, if_pos le_rfl, hea]
        have := hl.union hr
        rwa [Iic_union_Ici, continuousWithinAt_univ] at this
      · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hxa] with y hy
        simp only [hE, if_neg (not_le.2 (Set.mem_Ioi.1 hy))]
    have hD1 : ContDiffOn ℝ 1 D (Ioi 0) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (hDE x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hEc.congr (fun x hx => (hDE x hx).deriv)
    refine ⟨?_, ?_⟩
    · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hD1.congr (fun x hx => hdv x hx)
    · intro x hx
      have hanti := hconc.antitoneOn_deriv (fun y hy => (hder y hy).differentiableAt)
      constructor
      · by_cases hxa : x ≤ a
        · have := hanti hx (show (0:ℝ) < a from ha) hxa
          rw [hdv a ha] at this
          simp only [hD, if_pos le_rfl] at this
          rw [hDa] at this
          exact this
        · rw [hdv x hx]; simp only [hD, if_neg hxa]; exact le_rfl
      · -- deriv ≤ φ: limit at 0+
        have hKneg : K ≤ 0 := by
          rw [hK]
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          have : 1 ≤ Zq q W a := by
            unfold Zq; have := Wbar_nonneg W hnn a ha.le; nlinarith
          nlinarith
        have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
          have h1 : ContinuousWithinAt W (Ioi 0) 0 :=
            (hcont 0 (Set.mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
          have h2 : ContinuousAt (Zq q W) 0 := hZqc.continuousAt
          simp only [hg]
          exact ((continuousAt_const.mul h2).continuousWithinAt.add
            ((continuousWithinAt_const.mul h1).mul continuousWithinAt_const))
        have hg0 : g 0 ≤ φ := by
          simp only [hg, Zq_nonpos q W hneg 0 le_rfl]
          have : q * W 0 * K ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq.le (hnn 0)) hKneg
          linarith
        have hev : ∀ᶠ y in 𝓝[>] (0:ℝ), deriv (vbar Lv q φ W a) x ≤ g y := by
          filter_upwards [Ioo_mem_nhdsGT (lt_min hx ha)] with y hy
          have hy0 : 0 < y := hy.1
          have hyx : y ≤ x := hy.2.le.trans (min_le_left _ _)
          have hya : y ≤ a := hy.2.le.trans (min_le_right _ _)
          have := hanti hy0 hx hyx
          rw [hdv y hy0] at this
          simp only [hD, if_pos hya] at this
          exact this
        exact (ge_of_tendsto hlim hev).trans hg0
  · -- case a = 0: affine on (0, ∞)
    rw [← ha]
    set c := φ * (Zbar q W 0 + Lv.psiDerivZero / q) +
      Zq q W 0 * ((1 - φ * Zq q W 0) / (q * W 0)) with hc
    have heq : ∀ x, 0 < x → vbar Lv q φ W 0 x = x - 0 + c := fun x hx => by
      simp only [vbar, if_neg (not_le.2 hx), hc]
    have hderiv : ∀ x, 0 < x → HasDerivAt (vbar Lv q φ W 0) 1 x := fun x hx => by
      have : HasDerivAt (fun y : ℝ => y - 0 + c) 1 x := by
        simpa using ((hasDerivAt_id x).sub_const (0:ℝ)).add_const c
      apply this.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy using heq y hy
    refine ⟨?_, fun x hx => ?_⟩
    · have : ContDiffOn ℝ 2 (fun y : ℝ => y - 0 + c) (Ioi 0) := by fun_prop
      exact this.congr (fun x hx => heq x hx)
    · rw [(hderiv x hx).deriv]; exact ⟨le_rfl, hφ.le⟩

end AvramDividend.BailOut.VPAux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VPAux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc

/-- `ν`-almost every `y` is negative. -/
lemma ae_neg (T : LevyTriplet) : ∀ᵐ y ∂T.ν, y < 0 := by
  rw [ae_iff]
  have : {a : ℝ | ¬ a < 0} = Ici 0 := by ext y; simp
  rw [this]; exact T.ν_nonneg_support

lemma min_sq_integrable (T : LevyTriplet) : Integrable (fun y : ℝ => min 1 (y ^ 2)) T.ν := by
  refine ⟨(by fun_prop : Continuous fun y : ℝ => min 1 (y ^ 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)]
  exact T.ν_levy

/-- Generic integrability of the generator integrand of a `C²` function which is bounded on
`(-∞, x]`. -/
lemma integrand_integrable (T : LevyTriplet) (f : ℝ → ℝ) (hcont : Continuous f) (x : ℝ)
    (hx : 0 < x) (hC2 : ContDiffOn ℝ 2 f (Ioi 0)) (B : ℝ) (hB : ∀ z, z ≤ x → |f z| ≤ B) :
    Integrable (fun y => f (x + y) - f x - (if |y| < 1 then deriv f x * y else 0)) T.ν := by
  have h21 : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := by
    have := hC2
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at this
    exact this.2.2
  have hfd : ∀ z, 0 < z → DifferentiableAt ℝ f z := fun z hz =>
    ((hC2.differentiableOn (by norm_num)) z hz).differentiableAt (Ioi_mem_nhds hz)
  have hf'd : ∀ z, 0 < z → DifferentiableAt ℝ (deriv f) z := fun z hz =>
    ((h21.differentiableOn (by norm_num)) z hz).differentiableAt (Ioi_mem_nhds hz)
  have hf''c : ContinuousOn (deriv (deriv f)) (Ioi 0) := by
    have := h21
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi, contDiffOn_zero] at this
    exact this.2.2
  set δ : ℝ := min (x / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδx : δ ≤ x / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hsub : Icc (x - δ) x ⊆ Ioi 0 := fun z hz => by
    simp only [mem_Ioi]; linarith [hz.1]
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := x - δ) (b := x)).exists_bound_of_continuousOn
    (hf''c.mono hsub)
  set M := max M0 0 with hM
  have hMb : ∀ z ∈ Icc (x - δ) x, ‖deriv (deriv f) z‖ ≤ M := fun z hz =>
    (hM0 z hz).trans (le_max_left _ _)
  have hM0' : 0 ≤ M := le_max_right _ _
  -- local Taylor bound
  have htay : ∀ y, -δ ≤ y → y ≤ 0 → |f (x + y) - f x - deriv f x * y| ≤ M * y ^ 2 := by
    intro y hy1 hy2
    set g : ℝ → ℝ := fun t => f (x + t) - f x - deriv f x * t with hg
    have hgd : ∀ t ∈ Icc y 0, HasDerivAt g (deriv f (x + t) - deriv f x) t := by
      intro t ht
      have h1 : HasDerivAt (fun t => f (x + t)) (deriv f (x + t)) t := by
        have := (hfd (x + t) (by linarith [ht.1])).hasDerivAt
        exact this.comp_const_add x t
      have := (h1.sub_const (f x)).sub ((hasDerivAt_id' t).const_mul (deriv f x))
      rw [mul_one] at this
      exact this
    have hgb : ∀ t ∈ Icc y 0, ‖deriv g t‖ ≤ M * |y| := by
      intro t ht
      rw [(hgd t ht).deriv]
      have hmem1 : x + t ∈ Icc (x - δ) x := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmem2 : x ∈ Icc (x - δ) x := ⟨by linarith, le_rfl⟩
      have := (convex_Icc (x - δ) x).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hf'd z (hsub hz)) hMb hmem2 hmem1
      calc ‖deriv f (x + t) - deriv f x‖ ≤ M * ‖x + t - x‖ := this
        _ ≤ M * |y| := by
          apply mul_le_mul_of_nonneg_left _ hM0'
          rw [Real.norm_eq_abs, show x + t - x = t by ring]
          rw [abs_of_nonpos ht.2, abs_of_nonpos (hy2)]; linarith [ht.1]
    have := (convex_Icc y 0).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hgd t ht).differentiableAt) hgb ⟨le_rfl, hy2⟩ ⟨hy2, le_rfl⟩
    have hg0 : g 0 = 0 := by simp [hg]
    rw [hg0, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs] at this
    simp only [hg] at this
    have h0y : |0 - y| = |y| := by rw [zero_sub, abs_neg]
    rw [h0y] at this
    calc |f (x + y) - f x - deriv f x * y| ≤ M * |y| * |y| := this
      _ = M * y ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
  set C2 := 2 * B + |deriv f x| with hC2def
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x le_rfl)
  set C := M + C2 / δ ^ 2 with hCdef
  refine Integrable.mono' ((min_sq_integrable T).const_mul C) ?_ ?_
  · have hm : Measurable (fun y : ℝ => if |y| < 1 then deriv f x * y else 0) :=
      Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
        (by fun_prop) measurable_const
    exact (((hcont.comp (continuous_const.add continuous_id)).measurable.sub
      measurable_const).sub hm).aestronglyMeasurable
  · filter_upwards [ae_neg T] with y hy
    rw [Real.norm_eq_abs]
    by_cases hyd : -δ ≤ y
    · have hy1 : |y| < 1 := by rw [abs_lt]; constructor <;> linarith
      rw [if_pos hy1]
      have h1 := htay y hyd hy.le
      have h2 : min 1 (y ^ 2) = y ^ 2 := by
        apply min_eq_right; nlinarith
      rw [h2]
      have : M * y ^ 2 ≤ C * y ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
        simp only [hCdef]; have : 0 ≤ C2 / δ ^ 2 := by positivity
        linarith
      linarith
    · push Not at hyd
      have hfy := hB (x + y) (by linarith)
      have hfx := hB x le_rfl
      have hif : |(if |y| < 1 then deriv f x * y else 0)| ≤ |deriv f x| := by
        split_ifs with h
        · rw [abs_mul]; nlinarith [abs_nonneg (deriv f x)]
        · simp
      have hbd : |f (x + y) - f x - (if |y| < 1 then deriv f x * y else 0)| ≤ C2 := by
        calc _ ≤ |f (x + y)| + |f x| + |(if |y| < 1 then deriv f x * y else 0)| := by
              have := abs_sub (f (x + y) - f x) (if |y| < 1 then deriv f x * y else 0)
              have := abs_sub (f (x + y)) (f x)
              linarith
          _ ≤ C2 := by simp only [hC2def]; linarith
      have hmin : δ ^ 2 ≤ min 1 (y ^ 2) := by
        apply le_min
        · nlinarith
        · nlinarith
      have hC2nn : 0 ≤ C2 := by simp only [hC2def]; positivity
      have : C2 ≤ C2 / δ ^ 2 * min 1 (y ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hmin hC2nn
      have : C2 / δ ^ 2 * min 1 (y ^ 2) ≤ C * min 1 (y ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simp only [hCdef]; linarith
      linarith

end AvramDividend.BailOut.VPAux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VPAux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- `H(t) = Z(t) - q W(t)^2/W'(t)` is nonincreasing on `(0,∞)`. -/
lemma H_antitone (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0)
    (hpos : ∀ x, 0 < x → 0 < W x) (hd : ∀ x, 0 < x → 0 < deriv W x)
    (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b)
    (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    Zq q W t - q * W t * (W t / deriv W t) ≤ Zq q W s - q * W s * (W s / deriv W s) := by
  have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
  have hsub : uIcc s t ⊆ Ioi 0 := fun z hz => by
    rw [uIcc_of_le hst] at hz; exact lt_of_lt_of_le hs hz.1
  have hint : ∫ z in s..t, W z = Wbar W t - Wbar W s := by
    unfold Wbar
    rw [intervalIntegral.integral_interval_sub_left (W_ii W hcont hneg 0 t) (W_ii W hcont hneg 0 s)]
  have hdii : IntervalIntegrable (deriv W) volume s t :=
    (hdc.mono hsub).intervalIntegrable
  have hFTC : ∫ z in s..t, deriv W z = W t - W s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz => hWd z (hsub hz)) hdii
  set rt := W t / deriv W t with hrt
  have hle : ∫ z in s..t, W z ≤ ∫ z in s..t, rt * deriv W z := by
    apply intervalIntegral.integral_mono_on hst (W_ii W hcont hneg s t) (hdii.const_mul rt)
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hs hz.1
    have hr := hratio z t hz0 hz.2
    have hdz := hd z hz0
    have : W z = W z / deriv W z * deriv W z := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right hr hdz.le
  rw [intervalIntegral.integral_const_mul, hFTC, hint] at hle
  have hrs := hratio s t hs hst
  have hWs := hpos s hs
  unfold Zq
  nlinarith [mul_le_mul_of_nonneg_left hrs hWs.le]

/-- `G ≤ 0` iff `H ≤ 1/φ`. -/
lemma Gfun_eq_H (q φ : ℝ) (W : ℝ → ℝ) (x : ℝ) (hd : deriv W x ≠ 0) :
    Gfun q φ W x = deriv W x * (φ * (Zq q W x - q * W x * (W x / deriv W x)) - 1) := by
  unfold Gfun; field_simp; ring

/-- Above `d*` the function `G` is nonpositive, and `W(d*) > 0`. -/
lemma above_dStar (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0) (hnn : ∀ y, 0 ≤ W y)
    (hpos : ∀ x, 0 < x → 0 < W x) (hd : ∀ x, 0 < x → 0 < deriv W x)
    (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b)
    (hfin : dStar q φ W ≠ ⊤) :
    0 < W (dStar q φ W).toReal ∧
      ∀ z, 0 < z → (dStar q φ W).toReal ≤ z → Gfun q φ W z ≤ 0 := by
  set a := (dStar q φ W).toReal with ha
  have hH := H_antitone q hq W hcont hneg hpos hd hdc hratio
  set H : ℝ → ℝ := fun t => Zq q W t - q * W t * (W t / deriv W t) with hHdef
  have hGH : ∀ z, 0 < z → (Gfun q φ W z ≤ 0 ↔ φ * H z ≤ 1) := by
    intro z hz
    rw [Gfun_eq_H q φ W z (hd z hz).ne']
    constructor
    · intro h
      by_contra h'; push Not at h'
      have := mul_pos (hd z hz) (show 0 < φ * H z - 1 by linarith)
      linarith
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos (hd z hz).le (by linarith)
  -- existence of points with G ≤ 0 arbitrarily close above d*
  have hexists : ∀ ε, 0 < ε → ∃ y, 0 < y ∧ Gfun q φ W y ≤ 0 ∧ y < a + ε := by
    intro ε hε
    have hlt : dStar q φ W < ENNReal.ofReal (a + ε) := by
      rw [← ENNReal.ofReal_toReal hfin, ← ha]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    have hd' : dStar q φ W = ⨅ (y : ℝ) (_ : 0 < y) (_ : Gfun q φ W y ≤ 0), ENNReal.ofReal y := rfl
    rw [hd'] at hlt
    obtain ⟨y, hy⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hy0, hy'⟩ := iInf_lt_iff.1 hy
    obtain ⟨hGy, hy''⟩ := iInf_lt_iff.1 hy'
    exact ⟨y, hy0, hGy, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hy''⟩
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hG : ∀ z, 0 < z → a ≤ z → Gfun q φ W z ≤ 0 := by
    intro z hz haz
    rcases ha0.lt_or_eq with hapos | hazero
    · have hGa : Gfun q φ W a = 0 := Gfun_dStar_eq_zero q φ W hcont hdc hfin hapos
      have h1 := (hGH a hapos).1 hGa.le
      apply (hGH z hz).2
      have := hH a z hapos haz
      have hφ0 : 0 < φ := by linarith
      calc φ * H z ≤ φ * H a := mul_le_mul_of_nonneg_left this hφ0.le
        _ ≤ 1 := h1
    · obtain ⟨y, hy0, hGy, hyz⟩ := hexists z hz
      rw [← hazero, zero_add] at hyz
      apply (hGH z hz).2
      have := hH y z hy0 hyz.le
      have h1 := (hGH y hy0).1 hGy
      have hφ0 : 0 < φ := by linarith
      calc φ * H z ≤ φ * H y := mul_le_mul_of_nonneg_left this hφ0.le
        _ ≤ 1 := h1
  refine ⟨?_, hG⟩
  rcases ha0.lt_or_eq with hapos | hazero
  · exact hpos a hapos
  · -- a = 0: show W 0 > 0
    rw [← hazero]
    rcases (hnn 0).lt_or_eq with h | h
    · exact h
    exfalso
    -- W(y) → 0 as y ↓ 0, so H(y) → ≥ 1 > 1/φ
    set r1 := W 1 / deriv W 1 with hr1
    have hr1pos : 0 < r1 := div_pos (hpos 1 one_pos) (hd 1 one_pos)
    have hcW : ContinuousWithinAt W (Ici 0) 0 := hcont 0 (Set.mem_Ici.2 le_rfl)
    have hη : 0 < (1 - 1 / φ) / (q * r1) := by
      apply div_pos _ (by positivity)
      have : 1 / φ < 1 := by rw [div_lt_one (by linarith)]; exact hφ
      linarith
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.mp hcW _ hη
    obtain ⟨y, hy0, hGy, hyd⟩ := hexists (min δ 1) (lt_min hδ one_pos)
    rw [← hazero, zero_add] at hyd
    have hy1 : y ≤ 1 := hyd.le.trans (min_le_right _ _)
    have hWy : W y < (1 - 1 / φ) / (q * r1) := by
      have := hδb (Set.mem_Ici.2 hy0.le) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy0]; exact hyd.trans_le (min_le_left _ _))
      rw [Real.dist_eq, ← h, sub_zero, abs_of_nonneg (hnn y)] at this
      exact this
    have hry : W y / deriv W y ≤ r1 := hratio y 1 hy0 hy1
    have hZy : 1 ≤ Zq q W y := by
      unfold Zq; have := Wbar_nonneg W hnn y hy0.le; nlinarith
    have hHy : 1 / φ < H y := by
      simp only [hHdef]
      have h2 : q * W y * (W y / deriv W y) ≤ q * W y * r1 :=
        mul_le_mul_of_nonneg_left hry (mul_nonneg hq.le (hnn y))
      have h3 : q * W y * r1 < 1 - 1 / φ := by
        have := (lt_div_iff₀ (by positivity : 0 < q * r1)).1 hWy
        linarith
      linarith
    have h1 := (hGH y hy0).1 hGy
    have hφ0 : 0 < φ := by linarith
    have : 1 < φ * H y := by
      have := mul_lt_mul_of_pos_left hHy hφ0
      rwa [mul_one_div_cancel hφ0.ne'] at this
    linarith

end AvramDividend.BailOut.VPAux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VPAux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The function `F_K(z) = φ (Z̄(z) + A) + Z(z) K`. -/
noncomputable def Fb (A q φ : ℝ) (W : ℝ → ℝ) (K : ℝ) (z : ℝ) : ℝ :=
  φ * (Zbar q W z + A) + Zq q W z * K

lemma iteratedDeriv_two_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

lemma Fb_continuous (A q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) (K : ℝ) : Continuous (Fb A q φ W K) := by
  unfold Fb
  exact (continuous_const.mul ((Zbar_continuous q W hcont hneg).add continuous_const)).add
    ((Zq_continuous q W hcont hneg).mul continuous_const)

lemma Fb_hasDerivAt (A q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (K : ℝ)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Fb A q φ W K) (φ * Zq q W x + q * W x * K) x := by
  have := (((Zbar_hasDerivAt q W hcont x hx).add_const A).const_mul φ).add
    ((Zq_hasDerivAt q W hcont x hx).mul_const K)
  exact this

lemma Fb_deriv_hasDerivAt (A q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (K : ℝ)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (Fb A q φ W K)) (φ * (q * W x) + q * deriv W x * K) x := by
  have hWd : HasDerivAt W (deriv W x) x :=
    (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
  have h1 : HasDerivAt (fun z => φ * Zq q W z + q * W z * K)
      (φ * (q * W x) + q * deriv W x * K) x :=
    ((Zq_hasDerivAt q W hcont x hx).const_mul φ).add ((hWd.const_mul q).mul_const K)
  apply h1.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with z hz
  exact (Fb_hasDerivAt A q φ W hcont K z hz).deriv

lemma Fb_deriv2 (A q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (K : ℝ)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv 2 (Fb A q φ W K) x = φ * (q * W x) + q * deriv W x * K := by
  rw [iteratedDeriv_two_eq]; exact (Fb_deriv_hasDerivAt A q φ W hcont K hd x hx).deriv

lemma Fb_contDiffOn (A q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (K : ℝ)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0)) :
    ContDiffOn ℝ 2 (Fb A q φ W K) (Ioi 0) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (Fb_hasDerivAt A q φ W hcont K x hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx =>
    (Fb_deriv_hasDerivAt A q φ W hcont K hd x hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  have hc : ContinuousOn (fun x => φ * (q * W x) + q * deriv W x * K) (Ioi 0) := by
    have h1 : ContinuousOn W (Ioi 0) := hcont.mono Ioi_subset_Ici_self
    exact (continuousOn_const.mul (continuousOn_const.mul h1)).add
      ((continuousOn_const.mul hdc).mul continuousOn_const)
  exact hc.congr (fun x hx => (Fb_deriv_hasDerivAt A q φ W hcont K hd x hx).deriv)

/-- The generator integrand. -/
noncomputable def gi (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f (x + y) - f x - (if |y| < 1 then deriv f x * y else 0)

lemma gi_Fb (A q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) (K : ℝ) (x : ℝ) (hx : 0 < x) (y : ℝ) :
    gi (Fb A q φ W K) x y = φ * gi (Zbar q W) x y + K * gi (Zq q W) x y := by
  unfold gi
  rw [(Fb_hasDerivAt A q φ W hcont K x hx).deriv, (Zbar_hasDerivAt' q W hcont hneg x).deriv,
    (Zq_hasDerivAt q W hcont x hx).deriv]
  unfold Fb
  split_ifs <;> ring

/-- Harmonicity of `F_K` from that of `Z` and `Z̄ + A`. -/
lemma Fb_harmonic (T : LevyTriplet) (A q φ : ℝ) (hq : 0 < q) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (K : ℝ) (x : ℝ) (hx : 0 < x)
    (hZq : Integrable (gi (Zq q W) x) T.ν ∧ generator T (Zq q W) x - q * Zq q W x = 0)
    (hZb : Integrable (gi (Zbar q W) x) T.ν ∧
      generator T (Zbar q W) x - q * (Zbar q W x + A) = 0) :
    Integrable (gi (Fb A q φ W K) x) T.ν ∧
      generator T (Fb A q φ W K) x - q * Fb A q φ W K x = 0 := by
  have hfun : gi (Fb A q φ W K) x = fun y => φ * gi (Zbar q W) x y + K * gi (Zq q W) x y :=
    funext (gi_Fb A q φ W hcont hneg K x hx)
  have hint : Integrable (gi (Fb A q φ W K) x) T.ν := by
    rw [hfun]; exact (hZb.1.const_mul φ).add (hZq.1.const_mul K)
  refine ⟨hint, ?_⟩
  have hWd : HasDerivAt W (deriv W x) x :=
    (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
  -- second derivatives of Zq and Zbar
  have hZq2 : iteratedDeriv 2 (Zq q W) x = q * deriv W x := by
    rw [iteratedDeriv_two_eq]
    have : HasDerivAt (fun z => q * W z) (q * deriv W x) x := hWd.const_mul q
    apply this.congr_of_eventuallyEq _ |>.deriv
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (Zq_hasDerivAt q W hcont z hz).deriv
  have hZb2 : iteratedDeriv 2 (Zbar q W) x = q * W x := by
    rw [iteratedDeriv_two_eq]
    have : deriv (Zbar q W) = Zq q W := funext fun z => (Zbar_hasDerivAt' q W hcont hneg z).deriv
    rw [this]; exact (Zq_hasDerivAt q W hcont x hx).deriv
  have g1 := hZq.2
  have g2 := hZb.2
  unfold generator at g1 g2 ⊢
  rw [hZq2, (Zq_hasDerivAt q W hcont x hx).deriv] at g1
  rw [hZb2, (Zbar_hasDerivAt' q W hcont hneg x).deriv] at g2
  rw [Fb_deriv2 A q φ W hcont K hd x hx]
  have hI : (∫ y, (Fb A q φ W K (x + y) - Fb A q φ W K x -
      (if |y| < 1 then deriv (Fb A q φ W K) x * y else 0)) ∂T.ν) =
      φ * (∫ y, gi (Zbar q W) x y ∂T.ν) + K * (∫ y, gi (Zq q W) x y ∂T.ν) := by
    have : (fun y => Fb A q φ W K (x + y) - Fb A q φ W K x -
        (if |y| < 1 then deriv (Fb A q φ W K) x * y else 0)) = gi (Fb A q φ W K) x := rfl
    rw [this, hfun, integral_add (hZb.1.const_mul φ) (hZq.1.const_mul K), integral_const_mul,
      integral_const_mul]
  rw [hI, (Fb_hasDerivAt A q φ W hcont K x hx).deriv]
  have e1 : (∫ y, (Zq q W (x + y) - Zq q W x - (if |y| < 1 then q * W x * y else 0)) ∂T.ν) =
      ∫ y, gi (Zq q W) x y ∂T.ν := by
    unfold gi; rw [(Zq_hasDerivAt q W hcont x hx).deriv]
  have e2 : (∫ y, (Zbar q W (x + y) - Zbar q W x - (if |y| < 1 then Zq q W x * y else 0)) ∂T.ν) =
      ∫ y, gi (Zbar q W) x y ∂T.ν := by
    unfold gi; rw [(Zbar_hasDerivAt' q W hcont hneg x).deriv]
  rw [e1] at g1; rw [e2] at g2
  unfold Fb
  linear_combination φ * g2 + K * g1

lemma ae_neg' (T : LevyTriplet) : ∀ᵐ y ∂T.ν, y < 0 := ae_neg T

/-- The generator of `vbar` at `d*`: the core analytic statement of Lemma 5. -/
theorem lemma5_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (hnn : ∀ y, 0 ≤ W y) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b)
    (hfin : dStar q φ W ≠ ⊤)
    (hZq : ∀ x, 0 < x → Integrable (gi (Zq q W) x) Lv.triplet.ν ∧
      generator Lv.triplet (Zq q W) x - q * Zq q W x = 0)
    (hZb : ∀ x, 0 < x → Integrable (gi (Zbar q W) x) Lv.triplet.ν ∧
      generator Lv.triplet (Zbar q W) x - q * (Zbar q W x + Lv.psiDerivZero / q) = 0) :
    (∀ x : ℝ, 0 < x →
        Integrable (gi (vbar Lv q φ W (dStar q φ W).toReal) x) Lv.triplet.ν ∧
        generator Lv.triplet (vbar Lv q φ W (dStar q φ W).toReal) x -
            q * vbar Lv q φ W (dStar q φ W).toReal x ≤ 0) ∧
      (0 < dStar q φ W → ∀ x ∈ Set.Ioo 0 (dStar q φ W).toReal,
        generator Lv.triplet (vbar Lv q φ W (dStar q φ W).toReal) x -
            q * vbar Lv q φ W (dStar q φ W).toReal x = 0) := by
  set T := Lv.triplet with hT
  set A := Lv.psiDerivZero / q with hA
  set a := (dStar q φ W).toReal with ha_def
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  obtain ⟨hWa, hGabove⟩ := above_dStar q φ hq hφ W hcont hneg hnn hpos hd hdc hratio hfin
  obtain ⟨c1, c2, c3, c4⟩ := vbar_props_core Lv q φ hq hφ W hcont hneg hnn hpos hd hdc hratio
  rw [← ha_def] at hWa hGabove c1 c2 c3 c4
  set v := vbar Lv q φ W a with hv
  set Kf : ℝ → ℝ := fun b => (1 - φ * Zq q W b) / (q * W b) with hKf
  have hWge : ∀ z, a ≤ z → 0 < W z := fun z hz => by
    rcases hz.lt_or_eq with h | h
    · exact hpos z (lt_of_le_of_lt ha0 h)
    · rw [← h]; exact hWa
  -- v = F_{K_a} on (-∞, a]
  have hvF : ∀ z, z ≤ a → v z = Fb A q φ W (Kf a) z := fun z hz => by
    simp only [hv, vbar, if_pos hz, Fb, hKf, hA]
  have hFH : ∀ x, 0 < x → ∀ K, Integrable (gi (Fb A q φ W K) x) T.ν ∧
      generator T (Fb A q φ W K) x - q * Fb A q φ W K x = 0 := fun x hx K =>
    Fb_harmonic T A q φ hq W hcont hneg hd K x hx (hZq x hx) (hZb x hx)
  -- derivative of v
  have hdv : ∀ z, 0 < z → HasDerivAt v
      (if z ≤ a then φ * Zq q W z + q * W z * Kf a else 1) z := by
    intro z hz
    rcases ha0.lt_or_eq with ha | ha
    · exact vbar_hasDerivAt Lv q φ hq W hcont a ha hWa z hz
    · have hza : ¬ z ≤ a := by rw [← ha]; exact not_le.2 hz
      rw [if_neg hza]
      set c := v a with hc
      have heq : ∀ y, a < y → v y = y - a + c := fun y hy => by
        simp only [hv, hc, vbar, if_neg (not_le.2 hy), le_refl, if_true]
      have : HasDerivAt (fun y : ℝ => y - a + c) 1 z := by
        simpa using ((hasDerivAt_id z).sub_const a).add_const c
      apply this.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds (not_le.1 hza)] with y hy using heq y hy
  -- K is antitone on [a, ∞)
  have hKanti : AntitoneOn Kf (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · intro z hz
      apply ContinuousWithinAt.div
      · exact (continuous_const.sub (continuous_const.mul
          (Zq_continuous q W hcont hneg))).continuousWithinAt
      · exact continuousWithinAt_const.mul
          ((hcont z (Set.mem_Ici.2 (ha0.trans hz))).mono (Ici_subset_Ici.2 ha0))
      · exact (mul_pos hq (hWge z hz)).ne'
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 < z := lt_of_le_of_lt ha0 hz
      have hWd : HasDerivAt W (deriv W z) z :=
        (differentiableAt_of_deriv_ne_zero (hd z hz0).ne').hasDerivAt
      exact (((Zq_hasDerivAt q W hcont z hz0).const_mul φ).const_sub 1 |>.div
        (hWd.const_mul q) (mul_pos hq (hpos z hz0)).ne').differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 < z := lt_of_le_of_lt ha0 hz
      have hWd : HasDerivAt W (deriv W z) z :=
        (differentiableAt_of_deriv_ne_zero (hd z hz0).ne').hasDerivAt
      have hW0 := hpos z hz0
      have hKd : HasDerivAt Kf ((-(φ * (q * W z)) * (q * W z) -
          (1 - φ * Zq q W z) * (q * deriv W z)) / (q * W z) ^ 2) z := by
        have := ((Zq_hasDerivAt q W hcont z hz0).const_mul φ).const_sub 1 |>.div
          (hWd.const_mul q) (mul_pos hq hW0).ne'
        exact this
      rw [hKd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hG := hGabove z hz0 hz.le
      have : -(φ * (q * W z)) * (q * W z) - (1 - φ * Zq q W z) * (q * deriv W z) =
          q * Gfun q φ W z := by unfold Gfun; ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hq.le hG
  refine ⟨fun x hx => ?_, fun hd0 x hx => ?_⟩
  · rcases lt_or_ge x a with hxa | hxa
    · -- x < a: v = F_{K_a} near x
      have hev : v =ᶠ[𝓝 x] Fb A q φ W (Kf a) := by
        filter_upwards [Iio_mem_nhds hxa] with z hz using hvF z (Set.mem_Iio.1 hz).le
      have hdeq : deriv v x = deriv (Fb A q φ W (Kf a)) x := hev.deriv_eq
      have hgi : gi v x =ᵐ[T.ν] gi (Fb A q φ W (Kf a)) x := by
        filter_upwards [ae_neg T] with y hy
        unfold gi
        rw [hdeq, hvF (x + y) (by linarith), hvF x hxa.le]
      obtain ⟨h1, h2⟩ := hFH x hx (Kf a)
      refine ⟨h1.congr hgi.symm, ?_⟩
      have : generator T v x = generator T (Fb A q φ W (Kf a)) x := by
        have hi : (∫ y, gi v x y ∂T.ν) = ∫ y, gi (Fb A q φ W (Kf a)) x y ∂T.ν :=
          integral_congr_ae hgi
        unfold gi at hi
        unfold generator
        rw [hev.iteratedDeriv_eq 2, hdeq]
        rw [hdeq] at hi
        rw [hi]
      rw [this, hvF x hxa.le, h2]
    · -- x ≥ a
      set F := Fb A q φ W (Kf x) with hF
      set D : ℝ → ℝ := fun z => v z - F z with hD
      have hWx := hWge x hxa
      have hdF : ∀ z, 0 < z → HasDerivAt F (φ * Zq q W z + q * W z * Kf x) z := fun z hz =>
        Fb_hasDerivAt A q φ W hcont (Kf x) z hz
      have hone : ∀ z, 0 < z → φ * Zq q W z + q * W z * Kf z = 1 := fun z hz => by
        have := hpos z hz
        simp only [hKf]; field_simp; ring
      have hdvx : HasDerivAt v 1 x := by
        have := hdv x hx
        split_ifs at this with h
        · have hxa' : x = a := le_antisymm h hxa
          have h1 : φ * Zq q W x + q * W x * Kf a = 1 := by rw [← hxa']; exact hone x hx
          rwa [h1] at this
        · exact this
      have hdFx : HasDerivAt F 1 x := by
        have := hdF x hx; rwa [hone x hx] at this
      -- second derivative of v at x vanishes
      have hv2 : iteratedDeriv 2 v x = 0 := by
        rw [iteratedDeriv_two_eq]
        have h21 : ContDiffOn ℝ 1 (deriv v) (Ioi 0) := by
          have := c3
          rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
            contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at this
          exact this.2.2
        have hdiff : DifferentiableAt ℝ (deriv v) x :=
          ((h21.differentiableOn (by norm_num)) x hx).differentiableAt (Ioi_mem_nhds hx)
        have hone' : ∀ z ∈ Ici x, deriv v z = 1 := by
          intro z hz
          have hz0 : 0 < z := lt_of_lt_of_le hx hz
          rw [(hdv z hz0).deriv]
          split_ifs with h
          · have : z = a := le_antisymm h (hxa.trans hz)
            rw [← this]; exact hone z hz0
          · rfl
        have h0 : HasDerivWithinAt (deriv v) 0 (Ici x) x :=
          (hasDerivWithinAt_const x (Ici x) (1:ℝ)).congr (fun z hz => hone' z hz)
            (hone' x (Set.mem_Ici.2 le_rfl))
        exact (uniqueDiffWithinAt_Ici x).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt h0
      -- D on (-∞, 0]
      have hDneg : ∀ z, z ≤ 0 → D z = Kf a - Kf x := by
        intro z hz
        simp only [hD, hF]
        rw [hvF z (hz.trans ha0)]
        simp only [Fb, Zq_nonpos q W hneg z hz]; ring
      have hKax : Kf x ≤ Kf a := hKanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hxa) hxa
      -- D monotone on [0, x]
      have hDc : Continuous D := c1.sub (Fb_continuous A q φ W hcont hneg (Kf x))
      have hDmono : MonotoneOn D (Icc 0 x) := by
        have hdD : ∀ z ∈ Ioo 0 x, HasDerivAt D
            ((if z ≤ a then φ * Zq q W z + q * W z * Kf a else 1) -
              (φ * Zq q W z + q * W z * Kf x)) z := fun z hz =>
          (hdv z hz.1).sub (hdF z hz.1)
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hDc.continuousOn
        · rw [interior_Icc]; exact fun z hz => (hdD z hz).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro z hz
          rw [(hdD z hz).deriv]
          split_ifs with h
          · have : q * W z * Kf x ≤ q * W z * Kf a :=
              mul_le_mul_of_nonneg_left hKax (mul_nonneg hq.le (hnn z))
            linarith
          · have hz0 := hz.1
            have haz : a ≤ z := (not_le.1 h).le
            have hKzx : Kf x ≤ Kf z := hKanti (Set.mem_Ici.2 haz) (Set.mem_Ici.2 hxa) hz.2.le
            have : q * W z * Kf x ≤ q * W z * Kf z :=
              mul_le_mul_of_nonneg_left hKzx (mul_nonneg hq.le (hnn z))
            have := hone z hz0
            linarith
      have hD0x : D 0 ≤ D x :=
        hDmono (Set.mem_Icc.2 ⟨le_rfl, hx.le⟩) (Set.mem_Icc.2 ⟨hx.le, le_rfl⟩) hx.le
      have hDx : 0 ≤ D x := by
        rw [hDneg 0 le_rfl] at hD0x; linarith
      have hDle : ∀ y, y < 0 → D (x + y) ≤ D x := by
        intro y hy
        by_cases h : 0 ≤ x + y
        · exact hDmono (Set.mem_Icc.2 ⟨h, by linarith⟩) (Set.mem_Icc.2 ⟨hx.le, le_rfl⟩)
            (by linarith)
        · push Not at h
          rw [hDneg _ h.le]; rw [hDneg 0 le_rfl] at hD0x; exact hD0x
      -- integrability of D(x+y) - D(x)
      have hDd : Integrable (fun y => D (x + y) - D x) T.ν := by
        have hDC2 : ContDiffOn ℝ 2 D (Ioi 0) :=
          c3.sub (Fb_contDiffOn A q φ W hcont (Kf x) hd hdc)
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := x)).exists_bound_of_continuousOn
          hDc.continuousOn
        have hB : ∀ z, z ≤ x → |D z| ≤ M := by
          intro z hz
          by_cases h : 0 ≤ z
          · exact hM z ⟨h, hz⟩
          · push Not at h
            rw [hDneg z h.le, ← hDneg 0 le_rfl]; exact hM 0 ⟨le_rfl, hx.le⟩
        have := integrand_integrable T D hDc x hx hDC2 M hB
        have hdD0 : deriv D x = 0 := by
          have := hdvx.sub hdFx; rw [sub_self] at this; exact this.deriv
        simp only [hdD0, zero_mul, ite_self, sub_zero] at this
        exact this
      have hgiF := hFH x hx (Kf x)
      have hsplit : gi v x = fun y => gi F x y + (D (x + y) - D x) := by
        funext y
        unfold gi
        rw [hdvx.deriv, hdFx.deriv]
        simp only [hD]; ring
      have hintv : Integrable (gi v x) T.ν := by rw [hsplit]; exact hgiF.1.add hDd
      refine ⟨hintv, ?_⟩
      have hgen : generator T v x = generator T F x - T.σ ^ 2 / 2 * iteratedDeriv 2 F x +
          ∫ y, (D (x + y) - D x) ∂T.ν := by
        unfold generator
        rw [hv2, hdvx.deriv, hdFx.deriv]
        have e1 : (∫ y, (v (x + y) - v x - (if |y| < 1 then 1 * y else 0)) ∂T.ν) =
            ∫ y, gi v x y ∂T.ν := by unfold gi; rw [hdvx.deriv]
        have e2 : (∫ y, (F (x + y) - F x - (if |y| < 1 then 1 * y else 0)) ∂T.ν) =
            ∫ y, gi F x y ∂T.ν := by unfold gi; rw [hdFx.deriv]
        rw [e1, e2, hsplit, integral_add hgiF.1 hDd]
        ring
      have hF2 : iteratedDeriv 2 F x = -(Gfun q φ W x) / W x := by
        rw [hF, Fb_deriv2 A q φ W hcont (Kf x) hd x hx]
        simp only [hKf, Gfun]; field_simp; ring
      have hint_nonpos : ∫ y, (D (x + y) - D x) ∂T.ν ≤ 0 := by
        apply integral_nonpos_of_ae
        filter_upwards [ae_neg T] with y hy
        simp only [Pi.zero_apply]; linarith [hDle y hy]
      have hGx := hGabove x hx hxa
      have hterm : 0 ≤ T.σ ^ 2 / 2 * iteratedDeriv 2 F x := by
        rw [hF2]
        apply mul_nonneg (by positivity)
        exact div_nonneg (by linarith) hWx.le
      have hvx : v x = F x + D x := by simp only [hD]; ring
      rw [hgen, hvx]
      have := hgiF.2
      nlinarith
  · -- 0 < x < a
    have hxa := hx.2
    have hx0 := hx.1
    have hev : v =ᶠ[𝓝 x] Fb A q φ W (Kf a) := by
      filter_upwards [Iio_mem_nhds hxa] with z hz using hvF z (Set.mem_Iio.1 hz).le
    have hdeq : deriv v x = deriv (Fb A q φ W (Kf a)) x := hev.deriv_eq
    have hgi : gi v x =ᵐ[T.ν] gi (Fb A q φ W (Kf a)) x := by
      filter_upwards [ae_neg T] with y hy
      unfold gi
      rw [hdeq, hvF (x + y) (by linarith), hvF x hxa.le]
    obtain ⟨-, h2⟩ := hFH x hx0 (Kf a)
    have : generator T v x = generator T (Fb A q φ W (Kf a)) x := by
      have hi : (∫ y, gi v x y ∂T.ν) = ∫ y, gi (Fb A q φ W (Kf a)) x y ∂T.ν :=
        integral_congr_ae hgi
      unfold gi at hi
      unfold generator
      rw [hev.iteratedDeriv_eq 2, hdeq]
      rw [hdeq] at hi
      rw [hi]
    rw [this, hvF x hxa.le, h2]

end AvramDividend.BailOut.VPAux



open MeasureTheory
open scoped NNReal ENNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    (∀ x : ℝ, 0 < x →
        Integrable (fun y => AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal (x + y) -
            AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal x -
            (if |y| < 1 then deriv (AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal) x * y else 0))
          Lv.triplet.ν ∧
        AvramDividend.BailOut.generator Lv.triplet (AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal) x -
            q * AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal x ≤ 0) ∧
      (0 < AvramDividend.BailOut.dStar q φ W → ∀ x ∈ Set.Ioo 0 (AvramDividend.BailOut.dStar q φ W).toReal,
        AvramDividend.BailOut.generator Lv.triplet (AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal) x -
            q * AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal x = 0) := by
  obtain ⟨hpos, hd, -, hdc, hratio⟩ := AvramDividend.BailOut.scale_basic_facts Lv hL hq hW
  have hfin := (AvramDividend.BailOut.dStar_finite Lv hL hq hφ hW).ne
  exact AvramDividend.BailOut.VPAux.lemma5_core Lv q φ hq hφ W hW.2.2.1 hW.1 hW.2.1 hpos hd hdc
    hratio hfin
    (fun x hx => AvramDividend.BailOut.VP_Zq_harmonic Lv hL hq hW x hx)
    (fun x hx => AvramDividend.BailOut.VP_Zbar_harmonic Lv hL hq hW x hx)

