-- Prove2me | solution 1 for reflPot_integrand_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:36.89142+00:00
-- url     : https://prove2.me/submissions/b1cf8ad0-3f56-4ff1-aa72-b49dfc36ed72

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_94.hex_36.Thm_norm_one_sub_conj_mul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution {w : ℂ} (hw : w ≠ 0) :
    (fun η => Real.log ‖1 - conj η * w‖ * F η) =ᵐ[volume]
      fun η => Real.log ‖w‖ * F η + Real.log ‖(conj w)⁻¹ - η‖ * F η := by
  filter_upwards [ae_ne_point ((conj w)⁻¹)] with η hη
  rw [norm_one_sub_conj_mul hw, Real.log_mul (norm_ne_zero_iff.2 hw)
    (norm_ne_zero_iff.2 (sub_ne_zero.2 hη.symm))]
  ring
