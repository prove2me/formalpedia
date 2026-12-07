-- Prove2me | solution 1 for GlobalTheory.T.log_norm_integrable_poincare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:47:14.813865+00:00
-- url     : https://prove2.me/submissions/74a555b5-2a28-4884-bb11-f4aa08e12109

import Mathlib
import Definitions.hex_d3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormIntegrablePoincare
import Definitions.hex_d2.hex_bf.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointDimensionLtProjectiveLine_f9cea2a23bf32842
import Definitions.hex_d5.hex_d0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LogResolutionProjectiveLine_09840aae280abe50
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_30.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormIntegrablePoincareStatement
import Theorems.hex_23.hex_74.Thm_GlobalTheory_LogResInt_logNormIntegrablePoincare


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.AnalyticLogResolution → GlobalTheory.Published.AnalyticSetDimension → GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions.LogNormIntegrablePoincare := by
  first | exact @GlobalTheory.LogResInt.logNormIntegrablePoincare | exact GlobalTheory.LogResInt.logNormIntegrablePoincare | (intros; apply GlobalTheory.LogResInt.logNormIntegrablePoincare <;> assumption)
end _root_.GlobalTheory.T
