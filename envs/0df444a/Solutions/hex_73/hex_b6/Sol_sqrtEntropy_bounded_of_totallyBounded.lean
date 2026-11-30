-- Prove2me | solution 1 for sqrtEntropy_bounded_of_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:20.093444+00:00
-- url     : https://prove2.me/submissions/da629c34-7790-40c3-8c09-603e05487b02

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_6a.hex_d9.Thm_sqrtEntropy_anti_eps_of_totallyBounded

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} (hs : TotallyBounded s)
    {δ D : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc δ D, sqrtEntropy x s ≤ M := by
  use sqrtEntropy δ s
  intro x hx
  apply sqrtEntropy_anti_eps_of_totallyBounded hδ hx.1 hs
