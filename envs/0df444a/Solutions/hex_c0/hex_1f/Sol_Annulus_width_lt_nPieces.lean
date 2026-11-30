-- Prove2me | solution 1 for Annulus.width_lt_nPieces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:02.802813+00:00
-- url     : https://prove2.me/submissions/d7241350-dbf0-4ce9-b2bb-a06b24e642d0

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (Q : Plank) {w : ℝ} (hw : 0 < w) : Q.width < nPieces Q w * w := by
  have := Nat.lt_floor_add_one (Q.width / w)
  rw [div_lt_iff₀ hw] at this
  unfold nPieces; push_cast; linarith
end Annulus
