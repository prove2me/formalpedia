-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.cayley_algebraic_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:22:39.2261+00:00
-- url     : https://prove2.me/submissions/6520e6d7-2c33-44c4-a19c-6b74a4ffb03e

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_d4.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleyAlgebraicHolds
import Theorems.hex_7d.hex_70.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_UnitInverseArithmetic_fwd
import Theorems.hex_a8.hex_6e.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_UnitInverseArithmetic_bwd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
theorem _root_.solution : CayAlg := by
  intro k r
  refine ⟨fun X hX hu => ?_, fun g hg hu => ?_⟩
  · exact UnitInverseArithmetic.fwd hX hu
  · exact UnitInverseArithmetic.bwd hg hu
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
