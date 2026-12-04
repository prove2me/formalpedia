-- Prove2me | solution 1 for GlobalTheory.GoodLat.Road.mLatAnyLevel_of_fullLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:29.870275+00:00
-- url     : https://prove2.me/submissions/c0a206b3-9865-4da7-8bb3-217a5f333d36

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_1a.hex_01.Thm_GlobalTheory_GoodLat_Road_fullLat_of_kappa
import Theorems.hex_52.hex_73.Thm_GlobalTheory_GoodLat_Road_mjFull_of_fullLat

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
theorem _root_.solution (H : IntegralCuspFormsFullLattice) : MLatAnyLevel := by
  intro D T hT j hj w hw LL _ _ _ WL _ _ _ _ _ _ _ _ W _ _ G _ _ A ι hA J0 lam0 eC
  exact mjFull_of_fullLat T j w A ι hA (fullLat_of_kappa H T hT hj hw) J0 lam0 eC
end GlobalTheory.GoodLat.Road
