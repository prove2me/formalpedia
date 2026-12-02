-- Prove2me | solution 1 for SquareMaximality.Boundary.card_horizontalWindowStartsByColumn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:15.389231+00:00
-- url     : https://prove2.me/submissions/c09a2b21-504f-426d-9dfc-9cde7a109909

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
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

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution (R S p : ℕ) (V : Finset LatticePoint) :
    (horizontalWindowStartsByColumn R S p V).card =
      (horizontalWindowStarts R S p V).card := by
  classical
  apply Finset.card_bij (fun z _ => ⟨z.2, z.1⟩)
  · rintro ⟨x, y⟩ h
    simp only [horizontalWindowStartsByColumn, Finset.mem_sigma] at h
    simp only [horizontalWindowStarts, Finset.mem_sigma]
    have hy := mem_horizontalSection.mp h.2
    exact ⟨mem_line.mpr hy.1, hy.2⟩
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ h
    have hy : y₁ = y₂ := congrArg Sigma.fst h
    have hx : x₁ = x₂ := congrArg (fun z => z.2) h
    cases hx
    cases hy
    rfl
  · rintro ⟨y, x⟩ h
    simp only [horizontalWindowStarts, Finset.mem_sigma] at h
    refine ⟨⟨x, y⟩, ?_, rfl⟩
    simp only [horizontalWindowStartsByColumn, Finset.mem_sigma]
    exact ⟨mem_validWindowStarts.mpr (mem_meetingWindowStarts.mp h.2).1,
      mem_horizontalSection.mpr ⟨mem_line.mp h.1, h.2⟩⟩
end SquareMaximality.Boundary
