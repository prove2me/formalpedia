-- Prove2me | solution 1 for Annulus.Plank.mem_carrier_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:12.906129+00:00
-- url     : https://prove2.me/submissions/cb9d3eaf-58fe-427d-8773-12c30236e584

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
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P : Plank) (x : Plane) :
    x ∈ P.carrier ↔ |inner ℝ x P.n - P.mid| ≤ P.width / 2 := by
  simp only [carrier, mem_setOf_eq, mid, width, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
end Annulus.Plank
