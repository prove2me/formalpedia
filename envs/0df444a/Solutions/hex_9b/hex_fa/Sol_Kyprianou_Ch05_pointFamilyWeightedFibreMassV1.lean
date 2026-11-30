-- Prove2me | solution 1 for Kyprianou.Ch05.pointFamilyWeightedFibreMassV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:45:53.906115+00:00
-- url     : https://prove2.me/submissions/0d04b7a0-305c-4a07-8f7e-2d385cbd2a29

import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Data.ENNReal.Real
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
theorem solution
    {Omega E : Type} [MeasurableSpace E] (K : ℕ → Omega → ℕ) (Z : ℕ → ℕ → Omega → ℝ × E)
    (q : E → ℝ) (hq : Measurable q)
    (w : Omega)
    (hinj : ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j)
    (i : ℕ × ℕ) (hi : i.2 < K i.1 w) :
    (∫⁻ z in {(Z i.1 i.2 w).1} ×ˢ {y : E | 0 < q y},
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)) =
      ENNReal.ofReal (q (Z i.1 i.2 w).2) := by
  classical
  let S := {(Z i.1 i.2 w).1} ×ˢ {y : E | 0 < q y}
  have hS : MeasurableSet S := (measurableSet_singleton _).prod (measurableSet_lt measurable_const hq)
  let g : ℝ × E → ENNReal := S.indicator (fun z => ENNReal.ofReal (q z.2))
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp (hq.comp measurable_snd)).indicator hS
  change (∫⁻ z in S, ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)) = _
  rw [← lintegral_indicator hS,pointFamilyPairLIntegralV1 K Z w g hg]
  have hzero (j : ℕ × ℕ) (hji : j ≠ i) :
      (if j.2 < K j.1 w then g (Z j.1 j.2 w) else 0) = 0 := by
    by_cases hj : j.2 < K j.1 w
    · rw [if_pos hj]
      apply Set.indicator_of_notMem
      intro hm
      exact hji (hinj j i hj hi hm.1)
    · exact if_neg hj
  rw [tsum_eq_single i hzero,if_pos hi]
  by_cases hz : 0 < q (Z i.1 i.2 w).2
  · exact Set.indicator_of_mem (show Z i.1 i.2 w ∈ S from ⟨rfl,hz⟩) _
  · change S.indicator (fun z => ENNReal.ofReal (q z.2)) (Z i.1 i.2 w) = _
    rw [Set.indicator_of_notMem (show Z i.1 i.2 w ∉ S from fun h => hz h.2)]
    exact (ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hz)).symm
