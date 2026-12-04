-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PairNumberPullback.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:02:20.016492+00:00
-- url     : https://prove2.me/submissions/6d466eaf-d782-422c-b9fa-811ba6c0898b

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_0a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FieldExtensionIntersectionInvarianceStatement
import Definitions.hex_28.hex_ea.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSPullback
import Definitions.hex_b1.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PairNumberPullback
import Theorems.hex_3c.hex_b7.Thm_PositivityTheory_Xgn_t_s_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PairNumberPullback
namespace GlobalTheory.CompanionTheory.Ar.Num.PairNumberPullback
theorem _root_.solution : GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberPullback.Statement :=
  PositivityTheory.Xgn.t_s_pullback
end GlobalTheory.CompanionTheory.Ar.Num.PairNumberPullback
