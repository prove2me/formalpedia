-- Prove2me | solution 1 for DirichletBridge.inclusion_core_disk_eq_weightLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:12.786292+00:00
-- url     : https://prove2.me/submissions/6cc612b8-51a9-4d8b-8718-57b1a16e7280

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_dc.hex_d7.Thm_DirichletBridge_inclusion_coreToH01_coeFn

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
    inclusion unitDisk (coreToH01 unitDisk u) = weightLp unitDiskWeight u.property := by
  apply Lp.ext
  filter_upwards [inclusion_coreToH01_coeFn unitDisk u,
    (memLp_weight_test unitDiskWeight u.property).coeFn_toLp] with z hinc hweight
  rw [hinc]
  change (u : ℂ → ℝ) z = (memLp_weight_test unitDiskWeight u.property).toLp _ z
  rw [hweight]
  simp
end DirichletBridge
