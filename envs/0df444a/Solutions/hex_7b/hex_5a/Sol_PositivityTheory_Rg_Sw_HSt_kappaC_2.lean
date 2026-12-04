-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.kappaC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:26.697571+00:00
-- url     : https://prove2.me/submissions/52302a1a-3f40-4da5-978e-a3e8fd42fde6

import Mathlib
import Definitions.hex_05.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FderivDeterminantPowerColumnNeg
import Definitions.hex_cc.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyG
import Definitions.hex_e0.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyEq
import Definitions.hex_be.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CapelliDeterminantRisingFactorial
import Theorems.hex_28.hex_9c.Thm_PositivityTheory_Rg_Sw_HSt_CKC_capelli_determinant_rising_factorial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw.LVs
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution : KappaC := fun N t => CKC.capelli_determinant_rising_factorial t N
end PositivityTheory.Rg.Sw.HSt
