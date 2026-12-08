-- Prove2me | solution 2 for MeasureTheory.Determined.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:53:56.951397+00:00
-- url     : https://prove2.me/submissions/852da0cf-037c-4b47-b7bc-22e115de6b0d

module
public import Definitions.hex_1e.hex_67.Def_AddUN_UniversallyNull
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ClopenBox
public import Definitions.hex_ce.hex_21.Def_AddUN_CantorMeasure
set_option autoImplicit false
@[expose] public section
public section
open Set Filter Topology TopologicalSpace
open scoped ENNReal
open MeasureTheory
open MeasureTheory.Determined
variable {s t : Set ℕ} {E F : Set (ℕ → Bool)}
theorem solution (h : Determined s E) {w w' : ℕ → Bool} (hw : ∀ i ∈ s, w i = w' i) :
    w ∈ E ↔ w' ∈ E := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
