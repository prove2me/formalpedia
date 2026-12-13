-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveDiscountScaleUnbounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:49:53.296996+00:00
-- url     : https://prove2.me/submissions/47fec9e1-b21b-47ec-a12a-09a6b4b823be

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (p q b : ℝ) (hp : 0 < p) (hb : 0 ≤ b) (hroot : X.ψ p = q)
    (htail : ∀ θ > p, q < X.ψ θ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ∃ x > b, W b < W x := by
  by_contra! h
  have hB (x : ℝ) (hx : 0 ≤ x) : W x ≤ W b := by
    rcases le_or_gt x b with hx' | hx'
    · exact hW.2.2.2.1 hx hb hx'
    · exact h x hx'
  have hWb : 0 ≤ W b := hW.2.1 b hb
  have hC := (levy_laplace_exponent_continuousOn_nonnegative X).mono Ioi_subset_Ici_self
  have hc : ContinuousAt X.ψ p := (hC p hp).continuousAt (Ioi_mem_nhds hp)
  have hε : 0 < p / (W b+1) := div_pos hp (by linarith)
  obtain ⟨d,hd,hsmall⟩ := Metric.continuousAt_iff.mp hc _ hε
  let θ := p+d/2
  have hθp : p < θ := by dsimp [θ]; linarith
  have hθ0 := hp.trans hθp
  have hθdist : dist θ p < d := by
    rw [Real.dist_eq]; dsimp [θ]; rw [add_sub_cancel_left,abs_of_pos (half_pos hd)]
    exact half_lt_self hd
  have ha := htail θ hθp
  have hden : X.ψ θ-q < p/(W b+1) := by
    have hh := hsmall hθdist
    rw [Real.dist_eq,hroot,abs_of_pos (sub_pos.mpr ha)] at hh
    exact hh
  obtain ⟨hWi,hWL⟩ := hW.2.2.2.2 θ hθ0.le ha
  obtain ⟨hi,hL⟩ := positive_laplace_constant_reference θ hθ0
  have H := setIntegral_mono_on hWi (hi.mul_const (W b)) measurableSet_Ioi
    (fun x hx => mul_le_mul_of_nonneg_left (hB x hx.le) (Real.exp_pos _).le)
  rw [integral_mul_const,hWL,hL] at H
  have hA := mul_le_mul_of_nonneg_right H (sub_pos.mpr ha).le
  rw [inv_mul_cancel₀ (sub_ne_zero.mpr ha.ne')] at hA
  have hθh : 1 ≤ ((1/θ)*(W b)) * (X.ψ θ-q) := hA
  have hQ : (X.ψ θ-q) * (W b+1) < p := (lt_div_iff₀ (by linarith : 0 < W b+1)).mp hden
  have hD : (X.ψ θ-q)*W b < θ := by nlinarith [sub_pos.mpr ha, hθp]
  have hh : ((1/θ)*W b)*(X.ψ θ-q) < 1 := by
    rw [show ((1/θ)*W b)*(X.ψ θ-q) = ((X.ψ θ-q)*W b)/θ by ring]
    exact (div_lt_iff₀ hθ0).mpr (by simpa only [one_mul] using hD)
  exact (not_lt_of_ge hθh) hh
