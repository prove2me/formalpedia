-- Prove2me | solution 1 for GlobalTheory.GoodLat.Road.mLat_of_fullLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:38:29.964683+00:00
-- url     : https://prove2.me/submissions/7c4d4976-9dff-4047-b229-69b17132c90c

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_b0.hex_d5.Thm_GlobalTheory_GoodLat_Road_mLatAnyLevel_of_fullLattice
import Theorems.hex_e7.hex_8c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodBasisCentralIdempotents_MLat_of_anyLevel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
namespace GlobalTheory.GoodLat.Road
theorem _root_.solution (H : IntegralCuspFormsFullLattice) : MLat :=
  MLat.of_anyLevel (mLatAnyLevel_of_fullLattice H)
end GlobalTheory.GoodLat.Road
