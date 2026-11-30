-- Prove2me | solution 1 for fourier_lincomb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:33:37.515385+00:00
-- url     : https://prove2.me/submissions/520c0467-daff-46e5-84ca-fd9140d02c82

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f g : ℂ → ℂ} (hf : Integrable f) (hg : Integrable g) (a b z : ℂ) :
    𝓕 (fun ξ => a * f ξ + b * g ξ) z = a * 𝓕 f z + b * 𝓕 g z := by
  have h1 := (Real.fourierIntegral_convergent_iff (μ := volume) z).2 (hf.const_mul a)
  have h2 := (Real.fourierIntegral_convergent_iff (μ := volume) z).2 (hg.const_mul b)
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add]
  · congr 1; funext v; simp only [Circle.smul_def, smul_eq_mul]; ring
  · refine h1.congr (Eventually.of_forall fun v => ?_)
    simp only [Circle.smul_def, smul_eq_mul]; ring
  · refine h2.congr (Eventually.of_forall fun v => ?_)
    simp only [Circle.smul_def, smul_eq_mul]; ring
