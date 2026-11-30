-- Prove2me | solution 1 for Annulus.dist_eq_of_side
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:48.678522+00:00
-- url     : https://prove2.me/submissions/c6dfe9d9-853b-46c8-9e56-550c666c2efb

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
theorem _root_.solution (P : ι → Plank) (A : Finset ι) (k : ι) {x : Plane}
    (hx : inner ℝ x (outN P A k) < outC P A k) :
    |inner ℝ x (P k).n - (P k).mid| = (P k).width / 2 + (outC P A k - inner ℝ x (outN P A k)) := by
  unfold outN outC at *
  simp only [Plank.mid, Plank.width] at *
  by_cases hk : k ∈ A
  · simp only [hk, if_true] at hx ⊢
    rw [abs_of_neg (by linarith [(P k).a_le_b])]; ring
  · simp only [hk, if_false, inner_neg_right] at hx ⊢
    rw [abs_of_pos (by linarith [(P k).a_le_b])]; ring
end Annulus
