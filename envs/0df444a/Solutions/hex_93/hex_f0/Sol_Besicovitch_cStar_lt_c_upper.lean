-- Prove2me | solution 1 for Besicovitch.cStar_lt_c_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:02.17401+00:00
-- url     : https://prove2.me/submissions/7f063d26-f334-426f-b4db-f1424de64d68

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_d3.hex_2f.Thm_Besicovitch_IsEndpointPair_c_mem_isolation_box
public import Theorems.hex_1e.hex_b8.Thm_Besicovitch_endpoint_first_coordinates_bddBelow

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution (h : ∃ c B : ℝ, IsEndpointPair c B) :
    cStar < 13866128436518100 / 10 ^ 16 := by
  rcases h with ⟨c, B, h⟩
  exact lt_of_le_of_lt
    (csInf_le endpoint_first_coordinates_bddBelow ⟨B, h⟩) h.c_mem_isolation_box.2
end Besicovitch
