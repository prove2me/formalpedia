-- Prove2me | solution 1 for hasDerivAt_ofReal_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:57:44.020142+00:00
-- url     : https://prove2.me/submissions/f2722c81-7035-4dc3-9067-7bf3d499d310

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (e : ℂ) (ρ : ℝ) :
    HasDerivAt (fun ρ : ℝ => (ρ : ℂ) * e) e ρ := by
  simpa using ((hasDerivAt_id ρ).ofReal_comp).mul_const e
