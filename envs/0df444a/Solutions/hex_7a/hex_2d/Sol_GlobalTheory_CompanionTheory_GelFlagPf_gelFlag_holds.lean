-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelFlagPf.gelFlag_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:27.636421+00:00
-- url     : https://prove2.me/submissions/45ef8bee-a310-4994-a93e-413a095f1867

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_30.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommuteStatement
import Definitions.hex_8b.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormalStatement
import Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffMulRight
import Theorems.hex_1b.hex_e2.Thm_GlobalTheory_CompanionTheory_GelFlagPf_gelFlag_of
import Theorems.hex_3a.hex_92.Thm_GlobalTheory_T_gelfand_operator_normal
import Theorems.hex_5b.hex_c5.Thm_GlobalTheory_T_gelfand_operators_commute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelFlagPf
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.GelFlagPf
theorem _root_.solution : GelFlag := gelFlag_of GlobalTheory.T.gelfand_operators_commute GlobalTheory.T.gelfand_operator_normal
end GlobalTheory.CompanionTheory.GelFlagPf
