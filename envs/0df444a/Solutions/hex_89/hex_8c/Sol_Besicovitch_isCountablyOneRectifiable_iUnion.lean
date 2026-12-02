-- Prove2me | solution 1 for Besicovitch.isCountablyOneRectifiable_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:53.39744+00:00
-- url     : https://prove2.me/submissions/eaa49bb8-6955-4416-a4e2-a9a1222920eb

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
theorem _root_.solution {s : ℕ → Set X}
    (hs : ∀ i, IsCountablyOneRectifiable (s i)) :
    IsCountablyOneRectifiable (⋃ i, s i) := by
  classical
  choose f hf hnull using hs
  let g : ℕ → ℝ → X := fun n ↦ f n.unpair.1 n.unpair.2
  refine ⟨g, fun n ↦ hf n.unpair.1 n.unpair.2, ?_⟩
  apply measure_mono_null ?_ (measure_iUnion_null hnull)
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx.1
  refine mem_iUnion.mpr ⟨i, hxi, ?_⟩
  intro hxrange
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hxrange
  apply hx.2
  refine mem_iUnion.mpr ⟨Nat.pair i j, ?_⟩
  simpa [g] using hxj
end Besicovitch
