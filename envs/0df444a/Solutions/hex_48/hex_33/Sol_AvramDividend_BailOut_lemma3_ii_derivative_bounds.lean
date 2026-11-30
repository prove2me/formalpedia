-- Prove2me | solution 1 for AvramDividend.BailOut.lemma3_ii_derivative_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:03:51.249317+00:00
-- url     : https://prove2.me/submissions/d7be3227-9b58-4645-9ace-1f9c5d229c8e

import Mathlib
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_5b.hex_dd.Thm_AvramDividend_BailOut_scale_basic_facts
import Theorems.hex_ed.hex_b2.Thm_AvramDividend_BailOut_scale_zero_of_bv
import Theorems.hex_6f.hex_43.Thm_AvramDividend_BailOut_dStar_finite
import Theorems.hex_c1.hex_b8.Thm_AvramDividend_Classical_chat04_scale_zero_origin_of_unbounded_variation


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

namespace AvramDividend.BailOut.L3Aux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc
  AvramDividend.BailOut.VPAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- One-sided derivative of `Wbar` at `0` within `[0, ∞)`. -/
lemma Wbar_hasDerivWithinAt_zero (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) :
    HasDerivWithinAt (Wbar W) (W 0) (Ici 0) 0 := by
  unfold Wbar
  have hmeas : StronglyMeasurableAtFilter W (𝓝[Ioi 0] (0:ℝ)) volume :=
    (hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
      measurableSet_Ioi 0
  exact intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 0)
    (IntervalIntegrable.refl) (s := Ici 0) (t := Ioi 0) hmeas
    ((hcont 0 (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self)

/-- The derivative of `v̄_a` at `0` within `[0, ∞)`. -/
lemma vbar_hasDerivWithinAt_zero (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0) (a : ℝ) (ha : 0 < a) :
    HasDerivWithinAt (vbar Lv q φ W a)
      (φ * 1 + q * W 0 * ((1 - φ * Zq q W a) / (q * W a))) (Ici 0) 0 := by
  set K := (1 - φ * Zq q W a) / (q * W a) with hK
  set g1 : ℝ → ℝ := fun x => φ * (Zbar q W x + Lv.psiDerivZero / q) + Zq q W x * K with hg1
  have hZb : HasDerivAt (Zbar q W) 1 0 := by
    have := Zbar_hasDerivAt' q W hcont hneg 0
    rwa [Zq_nonpos q W hneg 0 le_rfl] at this
  have hZq : HasDerivWithinAt (Zq q W) (q * W 0) (Ici 0) 0 := by
    have := (Wbar_hasDerivWithinAt_zero W hcont).const_mul q
    have h2 := this.const_add 1
    exact h2
  have hg : HasDerivWithinAt g1 (φ * 1 + q * W 0 * K) (Ici 0) 0 := by
    have := ((hZb.hasDerivWithinAt.add_const (Lv.psiDerivZero / q)).const_mul φ).add
      (hZq.mul_const K)
    exact this
  apply hg.congr_of_eventuallyEq
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha)] with y hy
    simp only [vbar, if_pos (le_of_lt (Set.mem_Iio.mp hy)), hg1, hK]
  · simp only [vbar, if_pos ha.le, hg1, hK]

/-- Analytic core of Lemma 3(ii). -/
theorem l3ii_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (hnn : ∀ y, 0 ≤ W y) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b)
    (hfin : dStar q φ W ≠ ⊤) :
    (∀ x : ℝ, 0 < x →
        1 ≤ deriv (vbar Lv q φ W (dStar q φ W).toReal) x ∧
          deriv (vbar Lv q φ W (dStar q φ W).toReal) x ≤ φ) ∧
      (0 < dStar q φ W →
        HasDerivWithinAt (vbar Lv q φ W (dStar q φ W).toReal) 1
            (Set.Iic (dStar q φ W).toReal) (dStar q φ W).toReal ∧
          (W 0 = 0 →
            HasDerivWithinAt (vbar Lv q φ W (dStar q φ W).toReal) φ (Set.Ici 0) 0) ∧
          (0 < W 0 →
            ∃ D : ℝ, HasDerivWithinAt (vbar Lv q φ W (dStar q φ W).toReal) D (Set.Ici 0) 0 ∧
              D < φ)) := by
  obtain ⟨-, -, -, hslope⟩ := vbar_props_core Lv q φ hq hφ W hcont hneg hnn hpos hd hdc hratio
  refine ⟨hslope, fun hd0 => ?_⟩
  set a := (dStar q φ W).toReal with ha_def
  have ha : 0 < a := ENNReal.toReal_pos hd0.ne' hfin
  have hWa : 0 < W a := hpos a ha
  have hZa : 1 ≤ Zq q W a := by
    unfold Zq; have := Wbar_nonneg W hnn a ha.le; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h := (vbar_hasDerivAt Lv q φ hq W hcont a ha hWa a ha).hasDerivWithinAt (s := Iic a)
    rw [if_pos le_rfl] at h
    have h1 : φ * Zq q W a + q * W a * ((1 - φ * Zq q W a) / (q * W a)) = 1 := by
      field_simp; ring
    rwa [h1] at h
  · intro hW0
    have h := vbar_hasDerivWithinAt_zero Lv q φ W hcont hneg a ha
    rw [hW0] at h
    simpa using h
  · intro hW0
    refine ⟨_, vbar_hasDerivWithinAt_zero Lv q φ W hcont hneg a ha, ?_⟩
    have hK : (1 - φ * Zq q W a) / (q * W a) < 0 := by
      apply div_neg_of_neg_of_pos _ (by positivity)
      nlinarith
    have : q * W 0 * ((1 - φ * Zq q W a) / (q * W a)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hK
    linarith

/-! ### Lemma 3(iii) -/

/-- Once `G ≤ 0`, it stays `≤ 0`. -/
lemma Gfun_nonpos_propagate (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b)
    (a₀ a : ℝ) (ha₀ : 0 < a₀) (hle : a₀ ≤ a) (hG₀ : Gfun q φ W a₀ ≤ 0) :
    Gfun q φ W a ≤ 0 := by
  by_contra hGa
  push Not at hGa
  have hdiffW : ∀ x, 0 < x → DifferentiableAt ℝ W x :=
    fun x hx => differentiableAt_of_deriv_ne_zero (hd x hx).ne'
  -- the set where `G ≤ 0` inside `[a₀, a]`
  set T : Set ℝ := Icc a₀ a ∩ {t | Gfun q φ W t ≤ 0} with hT
  have hGc : ContinuousOn (Gfun q φ W) (Icc a₀ a) := fun t ht =>
    (Gfun_continuousAt q φ W hcont hdc t (lt_of_lt_of_le ha₀ ht.1)).continuousWithinAt
  have hTc : IsClosed T := hGc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hTne : T.Nonempty := ⟨a₀, ⟨left_mem_Icc.mpr hle, hG₀⟩⟩
  have hTb : BddAbove T := ⟨a, fun t ht => ht.1.2⟩
  set c := sSup T with hc
  have hcT : c ∈ T := hTc.csSup_mem hTne hTb
  have hc0 : 0 < c := lt_of_lt_of_le ha₀ hcT.1.1
  have hca : c < a := by
    rcases hcT.1.2.lt_or_eq with h | h
    · exact h
    · exact absurd hcT.2 (by rw [h]; exact not_le.mpr hGa)
  have hGpos : ∀ t ∈ Ioc c a, 0 < Gfun q φ W t := by
    intro t ht
    by_contra h
    push Not at h
    have : t ≤ c := le_csSup hTb ⟨⟨hcT.1.1.trans ht.1.le, ht.2⟩, h⟩
    linarith [ht.1]
  -- S = (φZ - 1)/(φ q W) is antitone on [c, a]
  set S : ℝ → ℝ := fun t => (φ * Zq q W t - 1) / (φ * q * W t) with hS
  have hSd : ∀ t, 0 < t → HasDerivAt S
      ((φ * (q * W t) * (φ * q * W t) - (φ * Zq q W t - 1) * (φ * q * deriv W t)) /
        (φ * q * W t) ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => φ * Zq q W t - 1) (φ * (q * W t)) t :=
      ((Zq_hasDerivAt q W hcont t ht).const_mul φ).sub_const 1
    have h2 : HasDerivAt (fun t => φ * q * W t) (φ * q * deriv W t) t :=
      (hdiffW t ht).hasDerivAt.const_mul (φ * q)
    exact h1.div h2 (by have := hpos t ht; positivity)
  have hSanti : AntitoneOn S (Icc c a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc c a)
    · intro t ht
      exact (hSd t (lt_of_lt_of_le hc0 ht.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]; intro t ht
      exact (hSd t (lt_trans hc0 ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      have ht0 : 0 < t := lt_trans hc0 ht.1
      rw [(hSd t ht0).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hG := hGpos t ⟨ht.1, ht.2.le⟩
      unfold Gfun at hG
      have hφq : 0 < φ * q := by positivity
      nlinarith
  have hSca := hSanti (left_mem_Icc.mpr hca.le) (right_mem_Icc.mpr hca.le) hca.le
  -- convert `G ≤ 0` to `S ≤ W/W'`
  have key : ∀ t, 0 < t → (Gfun q φ W t ≤ 0 ↔ S t ≤ W t / deriv W t) := by
    intro t ht
    have hWt := hpos t ht
    have hdt := hd t ht
    simp only [hS]
    rw [div_le_div_iff₀ (by positivity) hdt]
    unfold Gfun
    constructor <;> intro h <;> nlinarith
  have hSc := (key c hc0).1 hcT.2
  have hR := hratio c a hc0 hca.le
  have : S a ≤ W a / deriv W a := le_trans hSca (le_trans hSc hR)
  have := (key a (hc0.trans hca)).2 this
  linarith

/-- `G ≤ 0` above `d*` (when `d* < ∞`). -/
lemma Gfun_nonpos_above (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b)
    (hfin : dStar q φ W ≠ ⊤) (a : ℝ) (ha : (dStar q φ W).toReal < a) :
    Gfun q φ W a ≤ 0 := by
  have hlt : dStar q φ W < ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg ha)).2 ha
  have hd' : dStar q φ W = ⨅ (y : ℝ) (_ : 0 < y) (_ : Gfun q φ W y ≤ 0), ENNReal.ofReal y := rfl
  rw [hd'] at hlt
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hy0, hy'⟩ := iInf_lt_iff.1 hy
  obtain ⟨hGy, hy''⟩ := iInf_lt_iff.1 hy'
  have hya : y < a := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg ha)).1 hy''
  exact Gfun_nonpos_propagate q φ hq hφ W hcont hpos hd hdc hratio y a hy0 hya.le hGy

/-- Analytic core of Lemma 3(iii). -/
theorem l3iii_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hnn : ∀ y, 0 ≤ W y) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b)
    (hfin : dStar q φ W ≠ ⊤) (x : ℝ) (hx : 0 < x) :
    AntitoneOn (fun a => vbar Lv q φ W a x) (Set.Ioi (dStar q φ W).toReal) := by
  set d := (dStar q φ W).toReal with hd_def
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdiffW : ∀ x, 0 < x → DifferentiableAt ℝ W x :=
    fun x hx => differentiableAt_of_deriv_ne_zero (hd x hx).ne'
  set K : ℝ → ℝ := fun a => (1 - φ * Zq q W a) / (q * W a) with hK
  have hKd : ∀ a, 0 < a → HasDerivAt K (Gfun q φ W a / (q * W a ^ 2)) a := by
    intro a ha
    have h1 : HasDerivAt (fun a => 1 - φ * Zq q W a) (-(φ * (q * W a))) a := by
      have := ((Zq_hasDerivAt q W hcont a ha).const_mul φ).const_sub 1
      simpa using this
    have h2 : HasDerivAt (fun a => q * W a) (q * deriv W a) a :=
      (hdiffW a ha).hasDerivAt.const_mul q
    have h3 := h1.div h2 (by have := hpos a ha; positivity)
    have hWa := hpos a ha
    refine h3.congr_deriv ?_
    unfold Gfun
    field_simp
    ring
  set c := Lv.psiDerivZero / q with hc
  set B1 : ℝ → ℝ := fun a => φ * (Zbar q W x + c) + Zq q W x * K a with hB1
  set B2 : ℝ → ℝ := fun a => x - a + (φ * (Zbar q W a + c) + Zq q W a * K a) with hB2
  have hh1 : ∀ a, x ≤ a → vbar Lv q φ W a x = B1 a := fun a ha => by
    simp only [vbar, if_pos ha, hB1, hK, hc]
  have hh2 : ∀ a, a ≤ x → vbar Lv q φ W a x = B2 a := fun a ha => by
    rcases ha.lt_or_eq with h | h
    · simp only [vbar, if_neg (not_le.2 h), hB2, hK, hc]
    · subst h; simp only [vbar, le_refl, if_true, hB2, hK, hc]; ring
  set D : ℝ → ℝ := fun a => Zq q W (min a x) * (Gfun q φ W a / (q * W a ^ 2)) with hD
  have hB1d : ∀ a, 0 < a → HasDerivAt B1 (Zq q W x * (Gfun q φ W a / (q * W a ^ 2))) a := by
    intro a ha
    have := ((hKd a ha).const_mul (Zq q W x)).const_add (φ * (Zbar q W x + c))
    exact this
  have hB2d : ∀ a, 0 < a → HasDerivAt B2 (Zq q W a * (Gfun q φ W a / (q * W a ^ 2))) a := by
    intro a ha
    have hZb := Zbar_hasDerivAt q W hcont a ha
    have hZq := Zq_hasDerivAt q W hcont a ha
    have h := (((hasDerivAt_id a).const_sub x).add
      (((hZb.add_const c).const_mul φ).add (hZq.mul (hKd a ha))))
    have hWa := hpos a ha
    refine h.congr_deriv ?_
    have hKa : K a = (1 - φ * Zq q W a) / (q * W a) := rfl
    rw [hKa]
    field_simp
    ring
  -- derivative of `a ↦ vbar_a(x)` everywhere on `(0, ∞)`
  have hhd : ∀ a, 0 < a → HasDerivAt (fun a => vbar Lv q φ W a x) (D a) a := by
    intro a ha
    rcases lt_trichotomy a x with hax | hax | hax
    · have : D a = Zq q W a * (Gfun q φ W a / (q * W a ^ 2)) := by
        simp only [hD, min_eq_left hax.le]
      rw [this]
      apply (hB2d a ha).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hax] with y hy using hh2 y (le_of_lt hy)
    · subst hax
      have : D a = Zq q W a * (Gfun q φ W a / (q * W a ^ 2)) := by
        simp only [hD, min_self]
      rw [this]
      have hl : HasDerivWithinAt (fun b => vbar Lv q φ W b a)
          (Zq q W a * (Gfun q φ W a / (q * W a ^ 2))) (Iic a) a :=
        (hB2d a ha).hasDerivWithinAt.congr (fun y hy => hh2 y hy) (hh2 a le_rfl)
      have hr : HasDerivWithinAt (fun b => vbar Lv q φ W b a)
          (Zq q W a * (Gfun q φ W a / (q * W a ^ 2))) (Ici a) a :=
        (hB1d a ha).hasDerivWithinAt.congr (fun y hy => hh1 y hy) (hh1 a le_rfl)
      have := hl.union hr
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · have : D a = Zq q W x * (Gfun q φ W a / (q * W a ^ 2)) := by
        simp only [hD, min_eq_right hax.le]
      rw [this]
      apply (hB1d a ha).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hax] with y hy using hh1 y (le_of_lt hy)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi d)
  · intro a ha
    exact (hhd a (lt_of_le_of_lt hd0 ha)).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; intro a ha
    exact (hhd a (lt_of_le_of_lt hd0 ha)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]; intro a ha
    have ha0 : 0 < a := lt_of_le_of_lt hd0 ha
    rw [(hhd a ha0).deriv]
    have hG := Gfun_nonpos_above q φ hq hφ W hcont hpos hd hdc hratio hfin a ha
    have hZ : 0 ≤ Zq q W (min a x) := by
      have hm : 0 < min a x := lt_min ha0 hx
      unfold Zq
      have := Wbar_nonneg W hnn _ hm.le
      nlinarith
    have hWa := hpos a ha0
    simp only [hD]
    exact mul_nonpos_of_nonneg_of_nonpos hZ (div_nonpos_of_nonpos_of_nonneg hG (by positivity))

end AvramDividend.BailOut.L3Aux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L3Aux

open AvramDividend.BailOut

theorem lemma3_ii_full {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    (∀ x : ℝ, 0 < x →
        1 ≤ deriv (vbar Lv q φ W (dStar q φ W).toReal) x ∧
          deriv (vbar Lv q φ W (dStar q φ W).toReal) x ≤ φ) ∧
      (0 < dStar q φ W →
        HasDerivWithinAt (vbar Lv q φ W (dStar q φ W).toReal) 1
            (Set.Iic (dStar q φ W).toReal) (dStar q φ W).toReal ∧
          (¬ Lv.triplet.BoundedVariation →
            HasDerivWithinAt (vbar Lv q φ W (dStar q φ W).toReal) φ (Set.Ici 0) 0) ∧
          (Lv.triplet.BoundedVariation →
            ∃ D : ℝ, HasDerivWithinAt (vbar Lv q φ W (dStar q φ W).toReal) D (Set.Ici 0) 0 ∧
              D < φ)) := by
  obtain ⟨hpos, hd, -, hdc, hratio⟩ := scale_basic_facts Lv hL hq hW
  have hfin : dStar q φ W ≠ ⊤ := (dStar_finite Lv hL hq hφ hW).ne
  obtain ⟨h1, h2⟩ := l3ii_core Lv q φ hq hφ W hW.2.2.1 hW.1 hW.2.1 hpos hd hdc hratio hfin
  refine ⟨h1, fun hd0 => ?_⟩
  obtain ⟨h21, h22, h23⟩ := h2 hd0
  refine ⟨h21, fun hnbv => h22 ?_, fun hbv => h23 ?_⟩
  · obtain ⟨L, -, -, -, -, -, hBViff, -, -, -, -, -, hSc⟩ := classical_bridge Lv
    exact AvramDividend.Classical.chat04_scale_zero_origin_of_unbounded_variation L
      (fun h => hnbv (hBViff.1 h)) q hq W (hSc q W hq.le hW)
  · obtain ⟨hdr, hW0⟩ := scale_zero_of_bv Lv hL hq hW hbv
    rw [hW0]; exact one_div_pos.mpr hdr

theorem lemma3_iii_full {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    ∀ x : ℝ, 0 < x →
      AntitoneOn (fun a => vbar Lv q φ W a x) (Set.Ioi (dStar q φ W).toReal) := by
  obtain ⟨hpos, hd, -, hdc, hratio⟩ := scale_basic_facts Lv hL hq hW
  have hfin : dStar q φ W ≠ ⊤ := (dStar_finite Lv hL hq hφ hW).ne
  exact fun x hx => l3iii_core Lv q φ hq hφ W hW.2.2.1 hW.2.1 hpos hd hdc hratio hfin x hx

end AvramDividend.BailOut.L3Aux


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {𝓕 : MeasureTheory.Filtration NNReal mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    (∀ x : ℝ, 0 < x →
        1 ≤ deriv (AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal) x ∧
          deriv (AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal) x ≤ φ) ∧
      (0 < AvramDividend.BailOut.dStar q φ W →
        HasDerivWithinAt (AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal) 1
            (Set.Iic (AvramDividend.BailOut.dStar q φ W).toReal) (AvramDividend.BailOut.dStar q φ W).toReal ∧
          (¬ Lv.triplet.BoundedVariation →
            HasDerivWithinAt (AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal) φ (Set.Ici 0) 0) ∧
          (Lv.triplet.BoundedVariation →
            ∃ D : ℝ, HasDerivWithinAt (AvramDividend.BailOut.vbar Lv q φ W (AvramDividend.BailOut.dStar q φ W).toReal) D (Set.Ici 0) 0 ∧
              D < φ)) :=
  AvramDividend.BailOut.L3Aux.lemma3_ii_full Lv hL hq hφ hW

