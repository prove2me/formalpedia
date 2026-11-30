-- Prove2me | solution 1 for conj_fourierInv_of_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:18.932159+00:00
-- url     : https://prove2.me/submissions/eb5b7470-3455-4eb2-8d56-c126ebeb5d3e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (ψ : ℂ → ℂ) (hψ : ∀ x, conj (ψ x) = ψ x) (x : ℂ) :
    conj (𝓕⁻ ψ x) = 𝓕 ψ x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  congr 1; funext v
  simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ, inner_neg_right, neg_neg]
  congr 1
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]
  ring
