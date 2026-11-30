-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.AlmostEverywhereConstant.continuous_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:19.150422+00:00
-- url     : https://prove2.me/submissions/8033514f-dc31-4f3d-8cf4-13e535ab66ac

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_bc.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PAEConst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped symmDiff Topology ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap
open PositivityTheory.KB.SpectralGap.AlmostEverywhereConstant
variable {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  (μ : Measure S) [μ.IsHaarMeasure]
namespace PositivityTheory.KB.SpectralGap.AlmostEverywhereConstant
theorem _root_.solution : Continuous (tr : S → C(S, S)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_mul
end PositivityTheory.KB.SpectralGap.AlmostEverywhereConstant
