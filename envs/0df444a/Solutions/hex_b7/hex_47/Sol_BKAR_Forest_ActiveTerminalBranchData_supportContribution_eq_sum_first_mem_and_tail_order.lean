-- Prove2me | solution 1 for BKAR.Forest.ActiveTerminalBranchData.supportContribution_eq_sum_first_mem_and_tail_order
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:30:59.770082+00:00
-- url     : https://prove2.me/submissions/35018afc-4de6-47e7-ba6d-2510a942b5f5

import Definitions.hex_f2.hex_c0.Def_BKAR_CubePartition_Support_Growth
import Definitions.hex_96.hex_dc.Def_BKAR_CubePartition_Support_Contribution
import Theorems.hex_d7.hex_f5.Thm_BKAR_Forest_ActiveTerminalBranchData_supportContribution_def
import Theorems.hex_b3.hex_30.Thm_BKAR_Forest_ActiveTerminalBranchData_growth_support_eq_iff_first_mem_and_tail_order_mem_emptyStart
import Theorems.hex_16.hex_5c.Thm_BKAR_ForestIndex_ext
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail


set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
namespace BKAR.Forest.ActiveTerminalBranchData
theorem _root_.solution
    (data : ActiveTerminalBranchData (Forest.empty V))
    (I : ForestIndex V) (ρ : (Edge V → ℝ) → ℝ) :
    data.supportContribution I ρ =
      Finset.sum
        ((Forest.empty V).activeEdges.attach.filter
          (fun e => e.val ∈ I.edges ∧
            (data.tail e).order ∈ edgeSetOrders (I.edges.erase e.val)))
        (fun e => (data.growth e).terminal.orderedContribution
          (data.growthOrder e) ρ) := by
  have hfilter :
      (Forest.empty V).activeEdges.attach.filter
          (fun e => (data.growth e).support = I) =
        (Forest.empty V).activeEdges.attach.filter
          (fun e => e.val ∈ I.edges ∧
            (data.tail e).order ∈ edgeSetOrders (I.edges.erase e.val)) := by
    ext e
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right
      (fun _ =>
        data.growth_support_eq_iff_first_mem_and_tail_order_mem_emptyStart
          e I)
  rw [data.supportContribution_def I ρ, hfilter]
end BKAR.Forest.ActiveTerminalBranchData
