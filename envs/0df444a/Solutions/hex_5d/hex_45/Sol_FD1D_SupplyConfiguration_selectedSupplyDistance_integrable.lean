-- Prove2me | solution 1 for FD1D.SupplyConfiguration.selectedSupplyDistance_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:40:54.37488+00:00
-- url     : https://prove2.me/submissions/4ba9ef22-403d-48e0-aca9-e4af556eeffa

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Theorems.hex_fd.hex_a8.Thm_FD1D_SupplyConfiguration_countState_apply
import Theorems.hex_ee.hex_26.Thm_FD1D_SupplyConfiguration_selectedSupplyPoint_measurable
import Theorems.hex_f1.hex_de.Thm_FD1D_SupplyConfiguration_selectedSupplyPoint_mem_unit
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.weightedLevel_zero


attribute [local simp] FD1D.SupplyConfiguration.countState_apply

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Set MeasureTheory
open FD1D.SupplyConfiguration
variable {L m : ℕ}
namespace FD1D.SupplyConfiguration
theorem _root_.solution
    (C : SupplyConfiguration L m) (q : DyadicMass L)
    (fallback : Fin m) :
    IntegrableOn
      (fun u => |C.selectedSupplyPoint q fallback u - u|)
      (Icc (0 : ℝ) 1) := by
  apply Measure.integrableOn_of_bounded (by simp [Real.volume_Icc])
    ((C.selectedSupplyPoint_measurable q fallback).sub
      measurable_id).abs.aestronglyMeasurable (M := 1)
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro u hu
  change ‖|C.selectedSupplyPoint q fallback u - u|‖ ≤ 1
  rw [Real.norm_eq_abs, abs_abs]
  have hs := C.selectedSupplyPoint_mem_unit q fallback u
  exact abs_le.2 ⟨by linarith [hs.1, hu.2], by linarith [hs.2, hu.1]⟩
end FD1D.SupplyConfiguration
