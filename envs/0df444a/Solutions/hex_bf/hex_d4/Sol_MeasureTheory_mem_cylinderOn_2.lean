-- Prove2me | solution 2 for MeasureTheory.mem_cylinderOn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:00.893203+00:00
-- url     : https://prove2.me/submissions/699dea4f-e4fc-4783-8e33-8c1e322a7041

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
theorem solution {B : Finset ℕ} {v w : ℕ → Bool} : w ∈ cylinderOn B v ↔ ∀ i ∈ B, w i = v i := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold cylinderOn; first | tauto | simp_all | grind | aesop)
