-- Prove2me | solution 2 for block_extract_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:53:10.100237+00:00
-- url     : https://prove2.me/submissions/618426f5-f4c0-4370-b578-a7bad1832e8f

module
public import Definitions.hex_03.hex_c9.Def_LeanPool_FormalLearningTheory_Complexity_VCDimension
public import Definitions.hex_28.hex_43.Def_LeanPool_FormalLearningTheory_Criterion_PAC
public import Mathlib.Probability.Independence.Basic
public import Definitions.hex_84.hex_e7.Def_LeanPool_FormalLearningTheory_Complexity_Generalization_Core
public import Mathlib.Probability.ProductMeasure
public import Definitions.hex_9f.hex_5b.Def_LeanPool_FormalLearningTheory_Complexity_Generalization_Tail
set_option autoImplicit true
@[expose] public section
public section
universe u v
theorem solution {X : Type*} [MeasurableSpace X]
    (k m : ℕ) (j : Fin k) :
    Measurable (fun (ω : Fin (k * m) → X) => blockExtract k m ω j) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold blockExtract; first | fun_prop | continuity | measurability | simp_all | aesop)
