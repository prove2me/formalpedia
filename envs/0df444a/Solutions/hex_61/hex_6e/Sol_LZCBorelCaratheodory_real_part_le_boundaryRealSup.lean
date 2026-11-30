-- Prove2me | solution 1 for LZCBorelCaratheodory.real_part_le_boundaryRealSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:40:02.542835+00:00
-- url     : https://prove2.me/submissions/ce2a3a10-a451-4d34-8e3b-c83c681a2ca5

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory

set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section
namespace LZCBorelCaratheodory
theorem _root_.solution (g : ℂ → ℂ) (R : ℝ)
    (h_bdd : BddAbove {x | ∃ ζ : ℂ, ‖ζ‖ = R ∧ x = (g ζ).re})
    {ζ : ℂ} (hζ : ‖ζ‖ = R) :
    (g ζ).re ≤ boundaryRealSup g R := by
  unfold boundaryRealSup
  apply le_csSup h_bdd
  exact ⟨ζ, hζ, rfl⟩
end LZCBorelCaratheodory
