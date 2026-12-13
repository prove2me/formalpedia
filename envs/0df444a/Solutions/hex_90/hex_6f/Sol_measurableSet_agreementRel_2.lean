-- Prove2me | solution 2 for measurableSet_agreementRel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:34.069184+00:00
-- url     : https://prove2.me/submissions/fcfe80a1-2cb5-45bd-9e47-f1f5dd4dad65

module
public import Definitions.hex_c4.hex_57.Def_LeanPool_FormalLearningTheory_Complexity_Interpolation
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Definitions.hex_c2.hex_19.Def_LeanPool_FormalLearningTheory_Complexity_Amalgamation
set_option autoImplicit true
@[expose] public section
public section
universe u
open MeasureTheory
theorem solution
    {Θ₁ Θ₂ S : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    [MeasurableSpace S] [StandardBorelSpace S]
    (π₁ : Θ₁ → S) (π₂ : Θ₂ → S)
    (hπ₁ : Measurable π₁) (hπ₂ : Measurable π₂) :
    MeasurableSet (agreementRel π₁ π₂) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold agreementRel; first | fun_prop | continuity | measurability | simp_all | aesop)
