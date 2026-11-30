-- Prove2me | solution 1 for Annulus.excess_eq_excessF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:55.322468+00:00
-- url     : https://prove2.me/submissions/64ef8955-da02-485e-b309-b219706147a7

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Theorems.hex_b5.hex_07.Thm_Annulus_count_eq_countF

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (F : Finset Plank) : excess F = excessF (fun P : F => P.1) := by
  simp only [excess, excessF, count_eq_countF]
end Annulus
