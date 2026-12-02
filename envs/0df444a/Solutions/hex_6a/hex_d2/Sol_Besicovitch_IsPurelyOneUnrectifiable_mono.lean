-- Prove2me | solution 1 for Besicovitch.IsPurelyOneUnrectifiable.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:52.504235+00:00
-- url     : https://prove2.me/submissions/e4e43387-0123-45ee-9f1b-a91234cb218c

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
namespace IsPurelyOneUnrectifiable
theorem _root_.solution {s t : Set X} (hs : IsPurelyOneUnrectifiable s)
    (ht : t ⊆ s) : IsPurelyOneUnrectifiable t := by
  intro u hu
  exact measure_mono_null (inter_subset_inter_left u ht) (hs u hu)
end IsPurelyOneUnrectifiable
end Besicovitch
