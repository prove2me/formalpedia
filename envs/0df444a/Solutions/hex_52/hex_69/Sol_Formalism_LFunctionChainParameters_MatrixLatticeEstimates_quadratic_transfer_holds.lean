-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.MatrixLatticeEstimates.quadratic_transfer_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T10:45:12.118838+00:00
-- url     : https://prove2.me/submissions/8788515e-62db-446c-9bd3-35d00c4b8a32

import Definitions.hex_9d.hex_55.Def_Formalism_SizeWindowBrackets_FrameTraceRatioFinEquiv
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_de.hex_85.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TraceConjTransposeMulSelf
import Definitions.hex_4d.hex_e6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_CorollaryModelSideCondition
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Theorems.hex_68.hex_4d.Thm_Formalism_LFunctionChainParameters_MatrixLatticeEstimates_to_euclidean_lin_mul
import Theorems.hex_93.hex_0b.Thm_Formalism_LFunctionChainParameters_MatrixLatticeEstimates_to_euclidean_lin_trace
import Theorems.hex_b6.hex_4f.Thm_Formalism_LFunctionChainParameters_MatrixLatticeEstimates_weighted_frame_operator_to_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.CorankShareLayerCake.FR Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.MatrixLatticeEstimates
open Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare (hsSq)
namespace Formalism.LFunctionChainParameters.MatrixLatticeEstimates
theorem _root_.solution : BridgeQ := by
  intro I α _ _ _ ι _ _ B ga
  rw [weighted_frame_operator_to_lin, ← to_euclidean_lin_mul, to_euclidean_lin_trace, to_euclidean_lin_trace]
  exact ⟨rfl, rfl⟩
end Formalism.LFunctionChainParameters.MatrixLatticeEstimates
