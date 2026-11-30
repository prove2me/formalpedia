-- Prove2me | solution 1 for GlobalTheory.LatticePeriodEtaObj.latticePeriodEta_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:13:18.867869+00:00
-- url     : https://prove2.me/submissions/ca5e325e-71ae-41df-affd-46fd3c3643f7

import Mathlib
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeDiscriminantEqWeierstrassDiscr
import Definitions.hex_35.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairAgreement
import Definitions.hex_38.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticePeriodEtaObj
import Theorems.hex_22.hex_5c.Thm_GlobalTheory_LatticePeriodEtaProof_latticePeriodEta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticePeriodEtaObj
namespace GlobalTheory.LatticePeriodEtaObj
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement.LatticePeriodEta :=
  GlobalTheory.LatticePeriodEtaProof.latticePeriodEta
end GlobalTheory.LatticePeriodEtaObj
