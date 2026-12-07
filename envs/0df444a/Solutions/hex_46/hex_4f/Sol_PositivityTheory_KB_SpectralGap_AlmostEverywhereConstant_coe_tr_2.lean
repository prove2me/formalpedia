-- Prove2me | solution 2 for PositivityTheory.KB.SpectralGap.AlmostEverywhereConstant.coe_tr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:44.886484+00:00
-- url     : https://prove2.me/submissions/6e277152-6c99-41f9-b6bc-696fd4ef2ea1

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
theorem solution (g : S) : ⇑(tr g) = (g * ·) := by 
  rfl
