-- Prove2me | solution 1 for RMT.probability_compl_real_ge_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:32:29.370391+00:00
-- url     : https://prove2.me/submissions/ea64ee48-60a1-4546-a45d-45945343b4b4

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Set Ω) :
    1 - (μ s).toReal ≤ (μ sᶜ).toReal := by
  classical
  have hmeasure :
      μ Set.univ ≤ μ s + μ sᶜ := by
    calc
      μ Set.univ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
  have hfinite : μ s + μ sᶜ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ sᶜ⟩
  have hreal := ENNReal.toReal_mono hfinite hmeasure
  rw [IsProbabilityMeasure.measure_univ, ENNReal.toReal_one] at hreal
  rw [ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ sᶜ)] at hreal
  linarith
end RMT
