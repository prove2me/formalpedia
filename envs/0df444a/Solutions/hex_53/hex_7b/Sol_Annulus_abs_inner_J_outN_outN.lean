-- Prove2me | solution 1 for Annulus.abs_inner_J_outN_outN
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:03.156992+00:00
-- url     : https://prove2.me/submissions/e3cedcba-2a40-4aae-b360-59604482fa98

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
public import Theorems.hex_1b.hex_f3.Thm_Annulus_J_neg


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*}
namespace Annulus
theorem _root_.solution (P : ι → Plank) (A : Finset ι) (k l : ι) :
    |inner ℝ (J (outN P A k)) (outN P A l)| = |inner ℝ (J (P k).n) (P l).n| := by
  unfold outN; split_ifs <;> simp [inner_neg_right, inner_neg_left, J_neg]
end Annulus
