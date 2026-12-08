-- Prove2me | solution 3 for SeveralComplexVariables.continuous_torusMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:08.153757+00:00
-- url     : https://prove2.me/submissions/1bef0df8-afb9-4f31-a9bf-beb907b65868

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem solution {n : ℕ} (c : Fin n → ℂ) (R : ℝ) :
    Continuous (torusMap c (fun _ => R)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold torusMap; first | fun_prop | continuity | measurability | simp_all | aesop)
