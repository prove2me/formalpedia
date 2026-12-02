-- Prove2me | solution 1 for Besicovitch.IsCountablyOneRectifiable.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:49.195712+00:00
-- url     : https://prove2.me/submissions/0127121c-3299-4f62-8e27-5af107fdf6e2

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
namespace IsCountablyOneRectifiable
theorem _root_.solution {s t : Set X} (hs : IsCountablyOneRectifiable s)
    (ht : t ⊆ s) : IsCountablyOneRectifiable t := by
  obtain ⟨f, hf, hnull⟩ := hs
  refine ⟨f, hf, measure_mono_null ?_ hnull⟩
  intro x hx
  exact ⟨ht hx.1, hx.2⟩
end IsCountablyOneRectifiable
end Besicovitch
