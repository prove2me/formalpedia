-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.radius_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:34:24.632406+00:00
-- url     : https://prove2.me/submissions/b6989a39-9891-4964-b5a3-f458397f658b

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle
namespace GlobalTheory.RealPeriodCocycle
theorem _root_.solution (n : ℕ) : (0 : ℝ) < (2 * n + 1) * π := by positivity
end GlobalTheory.RealPeriodCocycle
