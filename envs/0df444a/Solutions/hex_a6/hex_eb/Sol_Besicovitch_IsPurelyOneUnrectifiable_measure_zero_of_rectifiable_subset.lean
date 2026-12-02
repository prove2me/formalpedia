-- Prove2me | solution 1 for Besicovitch.IsPurelyOneUnrectifiable.measure_zero_of_rectifiable_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:02.812188+00:00
-- url     : https://prove2.me/submissions/b83b466f-e899-4979-b87f-3e3de2582c3a

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Data.Nat.Pairing
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Theorems.hex_d1.hex_76.Thm_Besicovitch_isCountablyOneRectifiable_empty
attribute [local simp] Besicovitch.isCountablyOneRectifiable_empty

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped MeasureTheory NNReal
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
namespace IsPurelyOneUnrectifiable
theorem _root_.solution {s t : Set X}
    (hs : IsPurelyOneUnrectifiable s) (ht : IsCountablyOneRectifiable t) (hts : t ⊆ s) :
    μH[1] t = 0 := by
  simpa [inter_eq_right.mpr hts] using hs t ht
end IsPurelyOneUnrectifiable
end Besicovitch
