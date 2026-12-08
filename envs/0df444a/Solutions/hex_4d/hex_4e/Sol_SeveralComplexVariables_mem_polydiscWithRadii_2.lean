-- Prove2me | solution 2 for SeveralComplexVariables.mem_polydiscWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:00:21.294092+00:00
-- url     : https://prove2.me/submissions/ea468a91-88ad-4851-8e33-248728a2a652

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
theorem solution {ι : Type*} {c z : ι → ℂ} {r : ι → ℝ} :
    z ∈ polydiscWithRadii c r ↔ ∀ i, dist (z i) (c i) < r i := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold polydiscWithRadii; try unfold dist; first | tauto | simp_all | grind | aesop)
