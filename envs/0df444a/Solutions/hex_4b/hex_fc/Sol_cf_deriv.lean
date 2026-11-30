-- Prove2me | solution 1 for cf_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:30:40.168177+00:00
-- url     : https://prove2.me/submissions/9fcf7e93-c684-474a-a31d-7abd8988ca2f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_40.hex_7b.Thm_integral_exp_mul_deriv_of_periodic

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f f' : ℝ → ℂ} (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : Continuous f')
    (hper : f (2 * π) = f 0) (m : ℤ) : cf f' m = m * I * cf f m := by
  unfold cf
  rw [integral_exp_mul_deriv_of_periodic hf hf' hper m]
  ring
