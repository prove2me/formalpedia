-- Prove2me | solution 1 for Besicovitch.isCountablyOneRectifiable_of_measure_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:10:15.147626+00:00
-- url     : https://prove2.me/submissions/c433fbc1-744e-40a8-b980-ad04c2f1d19d

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Data.Nat.Pairing
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped MeasureTheory NNReal
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution [Nonempty X] {s : Set X}
    (hs : μH[1] s = 0) : IsCountablyOneRectifiable s := by
  let ⟨x⟩ := ‹Nonempty X›
  let f : ℕ → ℝ → X := fun _ _ ↦ x
  refine ⟨f, fun _ ↦ ⟨0, LipschitzWith.const _⟩, ?_⟩
  exact measure_mono_null sdiff_subset hs
end Besicovitch
