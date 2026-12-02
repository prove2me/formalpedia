-- Prove2me | solution 1 for SquareMaximality.Boundary.mem_internalRunStarts_iff_runStart_not_marked
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:15.923236+00:00
-- url     : https://prove2.me/submissions/ce265693-95e0-4ff6-bce8-4523ceff4914

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_17.hex_b4.Thm_SquareMaximality_Windows_internal_component_avoids_endpoints
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window


attribute [local simp] SquareMaximality.Boundary.mem_runStarts

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution {L a : ℕ} {B : Finset ℕ} :
    a ∈ internalRunStarts L B ↔ a ∈ runStarts L B ∧ ¬ runMarked L B a := by
  constructor
  · intro ha
    have hi := mem_internalRunStarts.mp ha
    have hends := internal_component_avoids_endpoints ha
    refine ⟨mem_runStarts.mpr ⟨hi.1, hi.2.2.1, Or.inr hi.2.2.2.1⟩, ?_⟩
    intro hm
    rcases hm with hzero | hL
    · omega
    · exact hends.2 hL
  · rintro ⟨ha, hmark⟩
    have hs := mem_runStarts.mp ha
    have hapos : 0 < a := by
      by_contra h
      apply hmark
      left
      omega
    have hpred : a - 1 ∉ B := by
      rcases hs.2.2 with hzero | hpred
      · omega
      · exact hpred
    refine mem_internalRunStarts.mpr ⟨hs.1, hapos, hs.2.1, hpred, ?_⟩
    intro hright
    apply hmark
    right
    rw [mem_rightBoundaryRun] at hright
    exact mem_intervalComponent.mpr ⟨hright.1, le_rfl, hright.2⟩
end SquareMaximality.Boundary
