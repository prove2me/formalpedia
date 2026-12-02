-- Prove2me | solution 1 for SquareMaximality.Boundary.encodedVacancies_subset_grid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:24:46.239253+00:00
-- url     : https://prove2.me/submissions/df447ed2-103f-418d-9934-f2c2593e3fd6

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_grid



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (A : Finset Point) :
    encodedVacancies R S A ⊆ grid R S := by
  intro z hz
  exact mem_grid.mpr ⟨(mem_encodedVacancies.mp hz).1,
    (mem_encodedVacancies.mp hz).2.1⟩
end SquareMaximality.Boundary
