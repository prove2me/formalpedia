-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P12.corollary_8_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:13:28.753106+00:00
-- url     : https://prove2.me/submissions/331451de-c25e-4bfb-928a-76d984e05ae9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_80.hex_3f.Thm_QAlgorithms_Papers_Independent_Support50_P12_theorem_8_1

open Filter MeasureTheory Set
open scoped Topology
open QAlgorithms.Papers.Independent.Support50.P12

noncomputable section

private def weight (t : PosReal) : ℝ := 1 / (1 + t.1) ^ 2

private def slopeKernel (x : ℝ) (t : PosReal) : ℝ := x / (x + t.1) / (1 + t.1)

private theorem kernel_factor (x : ℝ) (hx : 0 ≤ x) (t : PosReal) :
    representationKernel x t = (x - 1) * slopeKernel x t := by
  have ht : 0 < (t : ℝ) := t.2
  unfold representationKernel slopeKernel
  field_simp
  ring

private theorem integral_slope_limit (μ : Measure PosReal) (hw : Integrable weight μ) :
    Tendsto (fun x => ∫ t, slopeKernel x t ∂μ) (𝓝 (1 : ℝ)) (𝓝 (∫ t, weight t ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => 2 * weight t)
  · apply Eventually.of_forall
    intro x
    apply Measurable.aestronglyMeasurable
    unfold slopeKernel
    fun_prop
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num),
      gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with x hx hx₂
    apply Eventually.of_forall
    intro t
    have ht : 0 < (t : ℝ) := t.2
    have hxt : 0 < x + t.1 := add_pos hx ht
    have h1t : 0 < 1 + t.1 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ slopeKernel x t from by
      unfold slopeKernel
      positivity)]
    unfold slopeKernel weight
    have hbound : x / (x + t.1) ≤ 2 / (1 + t.1) := by
      apply (div_le_div_iff₀ hxt h1t).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hx₂.le) ht.le]
    calc
      _ ≤ (2 / (1 + t.1)) / (1 + t.1) := div_le_div_of_nonneg_right hbound h1t.le
      _ = _ := by rw [div_div, ← pow_two, mul_one_div]
  · exact hw.const_mul 2
  · apply Eventually.of_forall
    intro t
    have ht : 0 < (t : ℝ) := t.2
    have hc : ContinuousAt (fun x => slopeKernel x t) 1 := by
      unfold slopeKernel
      fun_prop (disch := positivity)
    have h_at_one : slopeKernel 1 t = weight t := by
      simp only [slopeKernel, weight, pow_two, div_div]
    rw [← h_at_one]
    exact hc.tendsto

private theorem derivative_of_representation {f : ℝ → ℝ} {a b : ℝ} {μ : Measure PosReal}
    (h : HalfLineRepresentation f a b μ) : HasDerivAt f (a + 2 * b + ∫ t, weight t ∂μ) 1 := by
  have hw : Integrable weight μ := by
    unfold weight
    simpa only [one_div, inv_pow] using h.2.1
  have h1 : f 1 = f 0 + a + b := by
    simpa [representationKernel] using (h.2.2 1 zero_le_one).2
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun x => a + b * (x + 1) + ∫ t, slopeKernel x t ∂μ) (𝓝 (1 : ℝ))
      (𝓝 (a + 2 * b + ∫ t, weight t ∂μ)) := by
    have hpol : ContinuousAt (fun x : ℝ => a + b * (x + 1)) 1 := by fun_prop
    convert hpol.tendsto.add (integral_slope_limit μ hw) using 2
    ring
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  have hne : ∀ᶠ x in 𝓝[≠] (1 : ℝ), x ≠ 1 :=
    (self_mem_nhdsWithin : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ 𝓝[≠] (1 : ℝ))
  filter_upwards [hne, nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with x hx hxpos
  have hscale : (∫ t, representationKernel x t ∂μ) =
      (x - 1) * (∫ t, slopeKernel x t ∂μ) := calc
    _ = ∫ t, (x - 1) * slopeKernel x t ∂μ := integral_congr_ae <|
      Eventually.of_forall (kernel_factor x hxpos.le)
    _ = _ := integral_const_mul _ _
  rw [slope_def_field, (h.2.2 x hxpos.le).2, h1, hscale]
  have hx₀ : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  ring

-- The representation theorem provides the measure and the limits used in this step.
private theorem normalization_of_halfLineRepresentation {f : ℝ → ℝ} {a b : ℝ} {μ : Measure PosReal}
    (h : HalfLineRepresentation f a b μ)
    (hb : Tendsto (fun x : ℝ => f x / x ^ 2) atTop (𝓝 b))
    (ha : a = f 1 - f 0 - b)
    (hn : ¬ ∃ P : Polynomial ℝ, ∀ x ≥ 0, f x = P.eval x) :
    DifferentiableAt ℝ f 1 ∧ ∃ (b : ℝ) (μ : Measure PosReal),
      0 ≤ b ∧ Tendsto (fun x : ℝ => f x / x ^ 2) atTop (𝓝 b) ∧
      0 < deriv f 1 - f 1 + f 0 - b ∧
      let q : PosReal → ℝ := fun t => 1 / (1 + t.1) +
        (f 1 - f 0 - b) / (deriv f 1 - f 1 + f 0 - b) * (1 / (1 + t.1) ^ 2)
      (∀ x ≥ 0, Integrable (fun t => q t * x - x / (x + t.1)) μ ∧
        f x = f 0 + b * x ^ 2 + ∫ t, (q t * x - x / (x + t.1)) ∂μ) ∧
      (b = 0 → 0 ≤ deriv f 1 → ∀ t, 0 ≤ q t) := by
  have hw : Integrable weight μ := by
    unfold weight
    simpa only [one_div, inv_pow] using h.2.1
  have hμ : μ ≠ 0 := by
    intro hzero
    apply hn
    refine ⟨Polynomial.C (f 0) + Polynomial.C a * Polynomial.X +
      Polynomial.C b * Polynomial.X ^ 2, fun x hx => ?_⟩
    simpa [hzero] using (h.2.2 x hx).2
  let m := ∫ t, weight t ∂μ
  have hm : 0 < m := by
    have hpos (t : PosReal) : 0 < weight t := by
      have ht : 0 < (t : ℝ) := t.2
      unfold weight
      positivity
    have hsupp : Function.support weight = univ := by
      ext t
      simp [Function.mem_support, (hpos t).ne']
    change 0 < ∫ t, weight t ∂μ
    rw [integral_pos_iff_support_of_nonneg (fun t => (hpos t).le) hw, hsupp, pos_iff_ne_zero]
    exact fun hz => hμ (Measure.measure_univ_eq_zero.mp hz)
  have hd := derivative_of_representation h
  have hd' : deriv f 1 = a + 2 * b + m := hd.deriv
  have hden : deriv f 1 - f 1 + f 0 - b = m := by linarith
  refine ⟨hd.differentiableAt, b, μ, h.1, hb, hden.symm ▸ hm, ?_, ?_⟩
  · intro x hx
    have hrew (t : PosReal) :
        (1 / (1 + t.1) + (f 1 - f 0 - b) / (deriv f 1 - f 1 + f 0 - b) * weight t) * x -
          x / (x + t.1) = representationKernel x t + (a / m * x) * weight t := by
      rw [hden, ← ha]
      unfold representationKernel
      ring
    change Integrable _ μ ∧ f x = f 0 + b * x ^ 2 + ∫ t, _ ∂μ
    rw [show (fun t : PosReal => (1 / (1 + t.1) +
      (f 1 - f 0 - b) / (deriv f 1 - f 1 + f 0 - b) * (1 / (1 + t.1) ^ 2)) * x -
      x / (x + t.1)) = _ from funext hrew]
    refine ⟨(h.2.2 x hx).1.add (hw.const_mul _), ?_⟩
    rw [integral_add (h.2.2 x hx).1 (hw.const_mul _), integral_const_mul]
    have hcancel : a / m * x * m = a * x := by field_simp
    rw [← show m = (∫ t, weight t ∂μ) from rfl, hcancel, (h.2.2 x hx).2]
    ring
  · intro hzero hder t
    dsimp only
    rw [hden, ← ha]
    have ht : 0 < (t : ℝ) := t.2
    have hbase : 0 < 1 + t.1 := by positivity
    have ham : 0 ≤ m + a := by linarith
    have hnum : 0 ≤ (1 + t.1) + a / m := by
      have hsmall : 0 ≤ 1 + a / m := by
        rw [← div_self hm.ne', ← add_div]
        exact div_nonneg ham hm.le
      linarith
    rw [show 1 / (1 + t.1) + a / m * (1 / (1 + t.1) ^ 2) =
        ((1 + t.1) + a / m) / (1 + t.1) ^ 2 by field_simp]
    positivity

theorem solution (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (ho : SemidefiniteOperatorConvex f)
    (hn : ¬ ∃ P : Polynomial ℝ, ∀ x ≥ 0, f x = P.eval x) :
    DifferentiableAt ℝ f 1 ∧ ∃ (b : ℝ) (mu : Measure PosReal),
      0 ≤ b ∧ Tendsto (fun x : ℝ => f x / x ^ 2) atTop (𝓝 b) ∧
      0 < deriv f 1 - f 1 + f 0 - b ∧
      let q : PosReal → ℝ := fun t => 1 / (1 + t.1) +
        (f 1 - f 0 - b) / (deriv f 1 - f 1 + f 0 - b) * (1 / (1 + t.1) ^ 2)
      (∀ x ≥ 0, Integrable (fun t => q t * x - x / (x + t.1)) mu ∧
        f x = f 0 + b * x ^ 2 + ∫ t, (q t * x - x / (x + t.1)) ∂mu) ∧
      (b = 0 → 0 ≤ deriv f 1 → ∀ t, 0 ≤ q t) := by
  obtain ⟨a, b, μ, h⟩ := (theorem_8_1 f hf).1.mp ho
  obtain ⟨hb, ha⟩ := (theorem_8_1 f hf).2.2 a b μ h
  exact normalization_of_halfLineRepresentation h hb ha hn

end
