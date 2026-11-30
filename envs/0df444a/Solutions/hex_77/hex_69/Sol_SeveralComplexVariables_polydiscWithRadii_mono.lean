-- Prove2me | solution 1 for SeveralComplexVariables.polydiscWithRadii_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:29:18.512069+00:00
-- url     : https://prove2.me/submissions/30125c67-1fe3-4192-8505-69583b6a9823

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {ι : Type*} (c : ι → ℂ) {r s : ι → ℝ}
    (hrs : ∀ i, r i ≤ s i) : polydiscWithRadii c r ⊆ polydiscWithRadii c s := by
  intro z hz
  exact mem_polydiscWithRadii.mpr fun i => (mem_polydiscWithRadii.mp hz i).trans_le (hrs i)
end SeveralComplexVariables
