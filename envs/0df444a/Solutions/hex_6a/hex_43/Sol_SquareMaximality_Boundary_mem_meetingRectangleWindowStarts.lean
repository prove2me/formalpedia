-- Prove2me | solution 1 for SquareMaximality.Boundary.mem_meetingRectangleWindowStarts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:14.927403+00:00
-- url     : https://prove2.me/submissions/43bf2593-61d0-410b-9487-8f7293ac763d

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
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
theorem _root_.solution {R S p q : ℕ} {V : Finset LatticePoint}
    {z : Σ _x : ℕ, ℕ} :
    z ∈ meetingRectangleWindowStarts R S p q V ↔
      z.1 + p ≤ R ∧ z.2 + q ≤ S ∧
        ∃ w ∈ V,
          z.1 ≤ w.1 ∧ w.1 ≤ z.1 + p ∧
          z.2 ≤ w.2 ∧ w.2 ≤ z.2 + q := by
  simp only [meetingRectangleWindowStarts, Finset.mem_sigma, mem_validWindowStarts,
    mem_meetingWindowStarts, mem_horizontalSection]
  constructor
  · rintro ⟨hx, hq, y, hysection, hzy, hyq⟩
    rcases hysection with ⟨hyS, hpmeet⟩
    rcases hpmeet with ⟨hpvalid, x, hxrow, hzx, hxp⟩
    exact ⟨hx, hq, (x, y), (mem_row.mp hxrow).2, hzx, hxp, hzy, hyq⟩
  · rintro ⟨hx, hq, ⟨x, y⟩, hxyV, hzx, hxp, hzy, hyq⟩
    refine ⟨hx, hq, y, ?_, hzy, hyq⟩
    refine ⟨?_, ⟨hx, x, ?_, hzx, hxp⟩⟩
    · omega
    · exact mem_row.mpr ⟨hxp.trans hx, hxyV⟩
end SquareMaximality.Boundary
