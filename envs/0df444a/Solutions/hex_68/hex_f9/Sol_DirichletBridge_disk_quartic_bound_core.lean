-- Prove2me | solution 1 for DirichletBridge.disk_quartic_bound_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:19.351904+00:00
-- url     : https://prove2.me/submissions/0e22ef9b-9f32-44a2-b8c3-3a1a2cca1c91

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_a5.hex_c5.Thm_DirichletBridge_inclusion_core_disk_eq_weightLp
public import Theorems.hex_ec.hex_44.Thm_DirichletBridge_energy_core_disk
public import Theorems.hex_48.hex_56.Thm_key_lower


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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (u : SmoothCore unitDisk) :
    ‖inclusion unitDisk (coreToH01 unitDisk u)‖ ^ 4 ≤
      (‖diskGreen (inclusion unitDisk (coreToH01 unitDisk u))‖ *
        ‖inclusion unitDisk (coreToH01 unitDisk u)‖) *
      energy unitDisk (coreToH01 unitDisk u) := by
  have h := (key_lower unitDiskWeight u.property).2.2.1
  simp only [← inclusion_core_disk_eq_weightLp, ← energy_core_disk] at h
  exact h.trans (mul_le_mul_of_nonneg_right (real_inner_le_norm _ _) (by
    unfold energy
    positivity))
end DirichletBridge
