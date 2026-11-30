-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.integrableOn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:08:42.724135+00:00
-- url     : https://prove2.me/submissions/cab0d11b-404a-44d2-982d-de9d1dda0170

import Definitions.hex_24.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAvg
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Definitions.hex_d7.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AeEqCosetAvgOfMemInvariantSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {S : Type} [MeasurableSpace S] {μ : Measure S} {D : Set S} {u v : S → ℝ}
    (hu : MemLp u 2 (μ.restrict D)) (hv : MemLp v 2 (μ.restrict D)) :
    IntegrableOn (fun x => u x * v x) D μ :=
  MemLp.integrable_mul (p := 2) (q := 2) hu hv
end PositivityTheory.KB.SpectralGap.PGap
