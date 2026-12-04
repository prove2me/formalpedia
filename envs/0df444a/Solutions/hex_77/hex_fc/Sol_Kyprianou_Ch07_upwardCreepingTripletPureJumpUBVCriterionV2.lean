-- Prove2me | solution 1 for Kyprianou.Ch07.upwardCreepingTripletPureJumpUBVCriterionV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T07:46:01.752435+00:00
-- url     : https://prove2.me/submissions/d650e408-4395-4777-86fd-ff40617c62e9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_36.hex_9b.Thm_Kyprianou_Ch07_pureJumpCreepingImpliesVigonIntegralFiniteV1
import Theorems.hex_3c.hex_79.Thm_Kyprianou_Ch07_pureJumpUBVFinitePositiveJumpMomentCreepsV1
import Theorems.hex_03.hex_d8.Thm_Kyprianou_Ch07_pureJumpNoncreepingVigonCollapsedTailGapV1
import Theorems.hex_78.hex_06.Thm_Kyprianou_Ch07_vigonCollapsedTailGapForcesIntegralDivergenceV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤)) :
    0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔ (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) < ⊤ := by
  constructor
  · exact Kyprianou.Ch07.pureJumpCreepingImpliesVigonIntegralFiniteV1 P X b sigma2 Pi hX hNonCompound hTriplet hGaussianZero hUnboundedVariation
  · intro hJ
    by_cases hpos : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) < ⊤
    · exact Kyprianou.Ch07.pureJumpUBVFinitePositiveJumpMomentCreepsV1 P X b sigma2 Pi hX hNonCompound hTriplet hGaussianZero hUnboundedVariation hpos
    · by_contra hnc
      have hi : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) = ⊤ := top_unique (le_of_not_gt hpos)
      have hgap := Kyprianou.Ch07.pureJumpNoncreepingVigonCollapsedTailGapV1 P X b sigma2 Pi hX hNonCompound hTriplet hGaussianZero hUnboundedVariation hi hnc
      have hj := Kyprianou.Ch07.vigonCollapsedTailGapForcesIntegralDivergenceV1 Pi hTriplet.2.1 hi hgap
      exact (ne_of_lt hJ) hj
