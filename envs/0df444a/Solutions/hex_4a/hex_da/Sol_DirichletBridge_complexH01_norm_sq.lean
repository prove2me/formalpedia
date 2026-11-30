-- Prove2me | solution 1 for DirichletBridge.complexH01_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:31.915304+00:00
-- url     : https://prove2.me/submissions/28733fba-5916-489f-9eec-1da3ed002753

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_11.hex_57.Thm_DirichletBridge_complexEnergyForm_self_eq_gradient_norm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (u : ComplexH01 Ω) :
    ‖u‖ ^ 2 = ‖complexInclusion Ω u‖ ^ 2 + (complexEnergyForm Ω u u).re := by
  rw [complexEnergyForm_self_eq_gradient_norm]
  change ‖(u : ComplexDomainJet Ω)‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl
end DirichletBridge
