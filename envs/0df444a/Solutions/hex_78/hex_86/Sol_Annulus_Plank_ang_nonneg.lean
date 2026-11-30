-- Prove2me | solution 1 for Annulus.Plank.ang_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:27.919136+00:00
-- url     : https://prove2.me/submissions/9c2ee493-8525-4b75-84d8-a2fb46f27102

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
theorem _root_.solution (P Q : Plank) : 0 ≤ P.ang Q := Real.arccos_nonneg _
end Annulus.Plank
