-- Prove2me | solution 1 for DirichletBridge.norm_inclusion_dilationH01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:57.837432+00:00
-- url     : https://prove2.me/submissions/20caff63-7719-4705-b9b9-5689a5665af2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_3f.hex_4a.Thm_DirichletBridge_norm_value_dilationH01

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hOpen : IsOpen Ω)
    (R : ℝ) (hR : 0 < R) (hΩ : Ω ⊆ ball (0 : ℂ) R) (u : H01 Ω) :
    ‖inclusion Ω u‖ = R * ‖inclusion unitDisk (dilationH01 Ω R hR hΩ u)‖ := by
  rw [norm_inclusion_eq_value Ω hOpen.measurableSet,
    norm_inclusion_eq_value unitDisk measurableSet_ball]
  exact norm_value_dilationH01 Ω R hR hΩ u
end DirichletBridge
