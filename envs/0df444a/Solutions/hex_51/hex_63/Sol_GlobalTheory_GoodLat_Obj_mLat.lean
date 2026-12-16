-- Prove2me | solution 1 for GlobalTheory.GoodLat.Obj.mLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:59:41.798484+00:00
-- url     : https://prove2.me/submissions/83e2b2f2-1208-400f-832c-868a61e104f0

import Mathlib
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfPow
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Definitions.hex_33.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCuspFormsFullLattice
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_GoodLat_Obj_integralCuspFormsFullLattice
import Theorems.hex_77.hex_2a.Thm_GlobalTheory_GoodLat_Road_mLat_of_fullLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Obj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
namespace GlobalTheory.GoodLat.Obj
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents.MLat :=
  GlobalTheory.GoodLat.Road.mLat_of_fullLattice integralCuspFormsFullLattice
end GlobalTheory.GoodLat.Obj
