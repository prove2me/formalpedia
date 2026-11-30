-- Prove2me | solution 1 for entropyIntegral_mono_D_of_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:15.839571+00:00
-- url     : https://prove2.me/submissions/14ef69c0-dab8-47a0-882d-b5466f223545

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_66.hex_2b.Thm_entropyIntegral_mono_D

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D₁ D₂ : ℝ}
    (hD : D₁ ≤ D₂)
    (hfinite₂ : entropyIntegralENNReal s D₂ ≠ ⊤) :
    entropyIntegral s D₁ ≤ entropyIntegral s D₂ :=
  entropyIntegral_mono_D hD hfinite₂
