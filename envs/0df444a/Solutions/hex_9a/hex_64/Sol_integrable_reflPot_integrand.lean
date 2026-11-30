-- Prove2me | solution 1 for integrable_reflPot_integrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:12.522146+00:00
-- url     : https://prove2.me/submissions/757bea41-74b8-465f-94b3-daae09579cf8

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_68.hex_62.Thm_BddSupp_integrable
public import Theorems.hex_cf.hex_99.Thm_integrable_log_mul
public import Theorems.hex_66.hex_b5.Thm_reflPot_integrand_ae_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution (hf : BddSupp F M ρ) (w : ℂ) :
    Integrable (fun η => Real.log ‖1 - conj η * w‖ * F η) := by
  by_cases hw : w = 0
  · simp [hw]
  · exact Integrable.congr ((hf.integrable.const_mul _).add (integrable_log_mul hf _))
      (reflPot_integrand_ae_eq hw).symm
