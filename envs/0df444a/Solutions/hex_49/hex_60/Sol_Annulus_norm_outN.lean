-- Prove2me | solution 1 for Annulus.norm_outN
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:42.47708+00:00
-- url     : https://prove2.me/submissions/ac2e6299-8899-405c-b0d0-af2633c8ce5d

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*}
namespace Annulus
theorem _root_.solution (P : ι → Plank) (A : Finset ι) (k : ι) : ‖outN P A k‖ = 1 := by
  unfold outN; split_ifs <;> simp [(P k).norm_n]
end Annulus
