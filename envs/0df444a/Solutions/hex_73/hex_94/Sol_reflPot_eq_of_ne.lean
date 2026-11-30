-- Prove2me | solution 1 for reflPot_eq_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:45.501608+00:00
-- url     : https://prove2.me/submissions/a8e7d6fb-edb2-44ec-b279-1e7ad3bae3ae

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
theorem _root_.solution (hf : BddSupp F M ρ) {w : ℂ} (hw : w ≠ 0) :
    reflPot F w = Real.log ‖w‖ * (∫ η, F η) + logPot F ((conj w)⁻¹) := by
  unfold reflPot logPot
  rw [integral_congr_ae (reflPot_integrand_ae_eq hw),
    integral_add (hf.integrable.const_mul _) (integrable_log_mul hf _), integral_const_mul]
