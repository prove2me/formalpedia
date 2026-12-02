-- Prove2me | solution 1 for SquareMaximality.Boundary.image_encodedVacancies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:59.84249+00:00
-- url     : https://prove2.me/submissions/bf9f6549-fae0-49e2-955a-4cc2da89254a

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_runStarts
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.Boundary.mem_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (A : Finset Point) :
    (encodedVacancies R S A).image ofNatPoint =
      rectangle 0 0 (R + 1) (S + 1) \ A := by
  classical
  ext p
  constructor
  · intro hp
    rw [Finset.mem_image] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    have hz' := mem_encodedVacancies.mp hz
    exact Finset.mem_sdiff.mpr ⟨ofNatPoint_mem_standardRectangle.mpr ⟨hz'.1, hz'.2.1⟩,
      hz'.2.2⟩
  · intro hp
    have hp' := Finset.mem_sdiff.mp hp
    have hpRect :
        ((0 : ℤ) ≤ p.1 ∧ p.1 < (R + 1 : ℕ)) ∧
        ((0 : ℤ) ≤ p.2 ∧ p.2 < (S + 1 : ℕ)) := by
      simpa [rectangle] using hp'.1
    let z : LatticePoint := (p.1.toNat, p.2.toNat)
    have hx0 : 0 ≤ p.1 := hpRect.1.1
    have hy0 : 0 ≤ p.2 := hpRect.2.1
    have hxR : p.1 ≤ (R : ℤ) := by omega
    have hyS : p.2 ≤ (S : ℤ) := by omega
    have hzval : ofNatPoint z = p := by
      apply Prod.ext <;> simp [z, ofNatPoint, hx0, hy0]
    rw [← hzval]
    exact Finset.mem_image.mpr ⟨z, mem_encodedVacancies.mpr ⟨by
      simpa [z] using Int.toNat_le.mpr hxR, by
      simpa [z] using Int.toNat_le.mpr hyS, by simpa [hzval] using hp'.2⟩, rfl⟩
end SquareMaximality.Boundary
