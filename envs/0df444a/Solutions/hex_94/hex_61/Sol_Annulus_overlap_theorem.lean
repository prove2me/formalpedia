-- Prove2me | solution 1 for Annulus.overlap_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:29.976528+00:00
-- url     : https://prove2.me/submissions/7678520a-7196-44b7-966a-f6fe253f44f4

module
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Definitions.hex_11.hex_2c.Def_PlanksLean_Overlap_Main
public import Theorems.hex_13.hex_dd.Thm_Annulus_cEq_pos
public import Theorems.hex_bc.hex_17.Thm_Annulus_overlap_theorem_cEq


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution : ∃ c > 0, OverlapTheoremWith c :=
  ⟨cEq, cEq_pos, overlap_theorem_cEq⟩
end Annulus
