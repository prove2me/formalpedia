-- Prove2me | solution 1 for Annulus.piece_subset_enlarged
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:15.475123+00:00
-- url     : https://prove2.me/submissions/ec33a56a-e9b6-4997-acdf-cef4ffd17f01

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
theorem _root_.solution (Q : Plank) {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j < nPieces Q w) :
    (piece Q hw j).carrier ⊆ enlarged Q w := by
  intro x hx
  simp only [Plank.carrier, piece, mem_setOf_eq] at hx
  simp only [enlarged, mem_setOf_eq, abs_le]
  have hj' : (j : ℝ) + 1 ≤ nPieces Q w := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := by positivity
  constructor <;> nlinarith
end Annulus
