-- Prove2me | solution 1 for Besicovitch.bddBelow_admissibleThresholds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:19.808337+00:00
-- url     : https://prove2.me/submissions/fd3049f2-0ff5-4c58-b28d-e2ad7673d126

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c2.hex_ad.Def_Besicovitch_Sigma_Basic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution :
    BddBelow {β : ℝ | 0 ≤ β ∧ ForcesOneRectifiability X (ENNReal.ofReal β)} :=
  ⟨0, fun _ h ↦ h.1⟩
end Besicovitch
