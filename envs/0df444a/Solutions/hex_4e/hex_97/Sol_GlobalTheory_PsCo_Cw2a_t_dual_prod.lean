-- Prove2me | solution 1 for GlobalTheory.PsCo.Cw2a.t_dual_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:04.181136+00:00
-- url     : https://prove2.me/submissions/5a8f94bb-866f-4f46-9044-4421fe06b7ad

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_eb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualProdLogDerivModSq
import Definitions.hex_77.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TDualProd
import Theorems.hex_1d.hex_61.Thm_GlobalTheory_dualProd_logDeriv_modSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Cw2a
namespace GlobalTheory.PsCo.Cw2a
theorem _root_.solution : T_dual_prod := by
  intro A _ _ D L la m J hD hsq
  exact GlobalTheory.dualProd_logDeriv_modSq (K := ℂ) D la m J hD hsq
end GlobalTheory.PsCo.Cw2a
