-- Prove2me | solution 1 for SquareMaximality.Boundary.meetingRectangleWindowStarts_eq_geometric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:10.501816+00:00
-- url     : https://prove2.me/submissions/938e3533-edd9-4639-80d9-d8213f539ef3

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_6a.hex_43.Thm_SquareMaximality_Boundary_mem_meetingRectangleWindowStarts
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


attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_runStarts

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution (R S p q : ℕ)
    (V : Finset LatticePoint) :
    meetingRectangleWindowStarts R S p q V =
      ((validWindowStarts R p).sigma fun _ => validWindowStarts S q).filter
        fun z => (rectangleWindow z.1 z.2 p q ∩ V).Nonempty := by
  ext z
  rw [mem_meetingRectangleWindowStarts]
  simp only [Finset.mem_filter, Finset.mem_sigma, mem_validWindowStarts]
  constructor
  · rintro ⟨hx, hy, w, hwV, hxw, hwxp, hyw, hwyq⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    exact ⟨w, Finset.mem_inter.mpr
      ⟨mem_rectangleWindow.mpr ⟨hxw, hwxp, hyw, hwyq⟩, hwV⟩⟩
  · rintro ⟨⟨hx, hy⟩, hne⟩
    rcases hne with ⟨w, hw⟩
    have hwi := Finset.mem_inter.mp hw
    have hrect := mem_rectangleWindow.mp hwi.1
    exact ⟨hx, hy, w, hwi.2, hrect.1, hrect.2.1, hrect.2.2.1, hrect.2.2.2⟩
end SquareMaximality.Boundary
