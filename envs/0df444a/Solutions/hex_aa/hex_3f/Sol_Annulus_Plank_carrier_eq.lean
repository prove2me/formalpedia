-- Prove2me | solution 1 for Annulus.Plank.carrier_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:43.005515+00:00
-- url     : https://prove2.me/submissions/3a9b15fb-3671-4234-8195-9d6d59da7b12

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Theorems.hex_5b.hex_7c.Thm_Annulus_Plank_mem_carrier_iff

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P : Plank) :
    P.carrier = {x | |inner ℝ x P.n - P.mid| ≤ P.width / 2} := by
  ext x; exact P.mem_carrier_iff x
end Annulus.Plank
