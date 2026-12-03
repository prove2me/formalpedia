-- Prove2me | solution 1 for P2M_GlobalTheory_MemLoc_Core___plusToB_de504e1725db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:35:48.292954+00:00
-- url     : https://prove2.me/submissions/860165b7-c383-4d3f-be1c-c145d2113033

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsData
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffGaloisTilt
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Theorems.hex_ae.hex_d9.Thm_GlobalTheory_MemLoc_plusToB_alg
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_MemLoc_plus_ext
import Theorems.hex_38.hex_88.Thm_GlobalTheory_MemLoc_Core_jP_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc
variable {l : ℕ} [Fact l.Prime]
variable (l)
variable {l}
open GlobalTheory.MemLoc.Core
variable (C : Core l)
namespace GlobalTheory.MemLoc.Core
theorem _root_.solution (x : BcrisP l) :
    C.ι (plusToB l x) = algebraMap (Per.BdRp l) (Per.BdR l) (C.jP x) :=
  RingHom.congr_fun (plus_ext (f := C.ι.comp (plusToB l))
    (f' := (algebraMap (Per.BdRp l) (Per.BdR l)).comp C.jP) fun y => by
      rw [RingHom.comp_apply, RingHom.comp_apply, plusToB_alg, jP_alg, C.ι_j]) x
end GlobalTheory.MemLoc.Core
