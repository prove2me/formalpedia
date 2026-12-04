-- Prove2me | solution 1 for GlobalTheory.Corev.CmTwoClosing.cmGoodModel_of_globalArtinReciprocity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:57:18.787594+00:00
-- url     : https://prove2.me/submissions/fe671c9b-d39c-477b-bfaa-4cecf0ed0e87

import Mathlib
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_7e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdealClassArtinSymbolOfGlobalArtinStatement
import Definitions.hex_86.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmLatticeGoodModelUnramifiedStatement
import Definitions.hex_b5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChebotarevDegreeOneValuationSubringsStatement
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmGoodModelOfGlobalArtinReciprocity
import Theorems.hex_c8.hex_c4.Thm_GlobalTheory_T_chebotarev_degreeOne_valuationSubrings
import Theorems.hex_ec.hex_7a.Thm_GlobalTheory_T_cmLattice_good_model_unramified
import Theorems.hex_25.hex_92.Thm_GlobalTheory_T_exists_idealClass_artinSymbol_of_globalArtin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Corev GlobalTheory.Corev.CmTwoClosing
namespace GlobalTheory.Corev.CmTwoClosing
theorem _root_.solution (hA : GlobalTheory.Published.GlobalArtinReciprocity) : Formalism.L2.Th1.CM.CM2 :=
  GlobalTheory.T.cmLattice_good_model_unramified (GlobalTheory.T.exists_idealClass_artinSymbol_of_globalArtin hA) GlobalTheory.T.chebotarev_degreeOne_valuationSubrings
end GlobalTheory.Corev.CmTwoClosing
