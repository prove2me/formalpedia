-- Prove2me | solution 1 for SquareMaximality.Boundary.exists_occupied_in_column
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:59.765395+00:00
-- url     : https://prove2.me/submissions/6da6136b-4cd8-4148-937e-773c65c109d4

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_7f.hex_2f.Thm_SquareMaximality_IsRectHull_exists_point_with_first_eq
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
attribute [local simp] SquareMaximality.Boundary.card_encodedVacancies

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    {x : ℕ} (hx : x ≤ R) :
    ∃ y ≤ S, ofNatPoint (x, y) ∈ A := by
  obtain ⟨p, hpA, hpX⟩ := hHull.exists_point_with_first_eq hconn
    (x := (x : ℤ)) (by positivity) (by exact_mod_cast Nat.lt_succ_of_le hx)
  have hpRect := hHull.2.2.1 hpA
  have hpBounds :
      ((0 : ℤ) ≤ p.1 ∧ p.1 < (R + 1 : ℕ)) ∧
      ((0 : ℤ) ≤ p.2 ∧ p.2 < (S + 1 : ℕ)) := by
    simpa [rectangle] using hpRect
  let y := p.2.toNat
  have hyS : y ≤ S := by
    apply Int.toNat_le.mpr
    omega
  have hpY : (y : ℤ) = p.2 := by
    simpa [y] using Int.toNat_of_nonneg hpBounds.2.1
  refine ⟨y, hyS, ?_⟩
  have hpEq : ofNatPoint (x, y) = p := by
    exact Prod.ext hpX.symm hpY
  simpa [hpEq] using hpA
end SquareMaximality.Boundary
