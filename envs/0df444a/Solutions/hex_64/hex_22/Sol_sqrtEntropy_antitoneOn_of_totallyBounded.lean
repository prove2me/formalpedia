-- Prove2me | solution 1 for sqrtEntropy_antitoneOn_of_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:27.726815+00:00
-- url     : https://prove2.me/submissions/b81ebd1c-ed66-4120-8e44-bf51885013b3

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
    {a D : ℝ} (ha : 0 < a) :
    AntitoneOn (fun x => sqrtEntropy x s) (Set.Icc a D) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  exact sqrtEntropy_anti_eps_of_totallyBounded hx_pos hxy hs
