-- Prove2me | solution 1 for Annulus.carrier_subset_enlarged
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:09.031573+00:00
-- url     : https://prove2.me/submissions/37a17618-bc7a-4459-a396-6588ea0997e1

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_c0.hex_1f.Thm_Annulus_width_lt_nPieces
public import Theorems.hex_5b.hex_7c.Thm_Annulus_Plank_mem_carrier_iff


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (Q : Plank) {w : ℝ} (hw : 0 < w) :
    Q.carrier ⊆ enlarged Q w := by
  intro x hx
  rw [Q.mem_carrier_iff] at hx
  have := width_lt_nPieces Q hw
  simp only [enlarged, mem_setOf_eq]
  linarith
end Annulus
