-- Prove2me | solution 1 for DirichletBridge.inclusion_unitDisk_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:25.63971+00:00
-- url     : https://prove2.me/submissions/35244a68-d8f6-49b8-9e13-75bc357169ff

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_95.hex_6e.Thm_greenOp_isCompactOperator
public import Theorems.hex_39.hex_e5.Thm_DirichletBridge_isCompactOperator_of_quartic_bound
public import Theorems.hex_e9.hex_02.Thm_DirichletBridge_disk_quartic_bound_H01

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
theorem _root_.solution : IsCompactOperator (inclusion unitDisk) := by
  have hG : IsCompactOperator diskGreen :=
    greenOp_isCompactOperator unitDiskWeight.meas unitDiskWeight.bound
  apply isCompactOperator_of_quartic_bound (inclusion unitDisk) diskGreen hG 1 zero_le_one
  intro u
  simp only [one_mul]
  have hE : energy unitDisk u ≤ ‖u‖ ^ 2 := by
    rw [norm_H01_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (disk_quartic_bound_H01 u).trans
    (mul_le_mul_of_nonneg_left hE (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
end DirichletBridge
