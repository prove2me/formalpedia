-- Prove2me | solution 1 for Annulus.hole_eq_holeF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:14.489845+00:00
-- url     : https://prove2.me/submissions/fb267326-507b-4ec1-bfc2-b658ff6c4b51

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (F : Finset Plank) : hole F = holeF (fun P : F => P.1) := by
  simp only [hole, holeF]
  congr 1
  ext x
  simp
end Annulus
