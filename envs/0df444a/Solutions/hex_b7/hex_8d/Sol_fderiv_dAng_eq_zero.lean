-- Prove2me | solution 1 for fderiv_dAng_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:56.356038+00:00
-- url     : https://prove2.me/submissions/b41b9bc5-02c6-4558-a4ba-3002f5017c78

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_d9.hex_b5.Thm_hasDerivAt_angular


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) {r θ : ℝ} {ψ : ℂ → ℝ}
    (hF : DifferentiableAt ℂ F (r * exp (θ * I)))
    (hψ : DifferentiableAt ℝ ψ (F (r * exp (θ * I))))
    (hzero : ∀ t : ℝ, ψ (F (r * exp (t * I))) = 0) :
    fderiv ℝ ψ (F (r * exp (θ * I))) (dAng F r θ) = 0 := by
  have hγ := hasDerivAt_angular (r := r) (θ := θ) hF
  have h := hψ.hasFDerivAt.comp_hasDerivAt θ hγ
  have h0 : HasDerivAt (fun t : ℝ => ψ (F (r * exp (t * I)))) 0 θ := by
    have : (fun t : ℝ => ψ (F (r * exp (t * I)))) = fun _ => 0 := funext hzero
    rw [this]; exact hasDerivAt_const θ 0
  have := h.unique h0
  simpa [dAng] using this
