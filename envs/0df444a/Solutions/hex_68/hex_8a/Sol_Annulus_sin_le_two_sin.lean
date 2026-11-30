-- Prove2me | solution 1 for Annulus.sin_le_two_sin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:39.473028+00:00
-- url     : https://prove2.me/submissions/ef6ac054-bdb6-474b-89f2-2f45edcd5290

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_b6.hex_34.Thm_Annulus_sin_add_le_add
public import Theorems.hex_27.hex_89.Thm_P2M_Annulus_sin_le_sin_of_le__12789f41a7a5

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {x β : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) (hβ' : β ≤ π / 2)
    (hxβ : x ≤ 2 * β) : Real.sin x ≤ 2 * Real.sin β := by
  have hβ : 0 ≤ β := by linarith
  have hsβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ (by linarith [pi_pos])
  rcases le_total x β with h | h
  · have := sin_le_sin_of_le' hx h hβ'; linarith
  · have e : x = (x - β) + β := by ring
    rw [e]
    refine (sin_add_le_add (by linarith) (by linarith) hβ hβ').trans ?_
    have := sin_le_sin_of_le' (x := x - β) (y := β) (by linarith) (by linarith) hβ'
    linarith
end Annulus
