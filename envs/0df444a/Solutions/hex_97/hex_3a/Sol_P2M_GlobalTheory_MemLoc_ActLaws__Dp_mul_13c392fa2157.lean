-- Prove2me | solution 1 for P2M_GlobalTheory_MemLoc_ActLaws__Dp_mul_13c392fa2157
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:41:34.909152+00:00
-- url     : https://prove2.me/submissions/6e27cfc8-4403-4a18-adca-1653d5aedb2c

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Theorems.hex_e5.hex_5b.Thm_P2M_GlobalTheory_MemLoc_ActLaws_awayMap_comp__224bd485e116
import Theorems.hex_fa.hex_2d.Thm_GlobalTheory_MemLoc_ActLaws_bdRp_ext_pt
import Theorems.hex_2d.hex_b4.Thm_DividedPowerAlgebraMap_Bridge_sigDp_alg
import Theorems.hex_1d.hex_56.Thm_GlobalTheory_RingIface_sigDp_alg
import Theorems.hex_16.hex_91.Thm_P2M_FrobeniusKernel_Bridge_RingBasics_ker___3736530ab42f
import Theorems.hex_8d.hex_a6.Thm_P2M_FrobeniusMulA_Bridge_RingBasics__A_mul_26e7061a6108
import Theorems.hex_a6.hex_d6.Thm_P2M_GlobalTheory_RingBasics__A_mul_c42070062ef6
import Theorems.hex_a5.hex_da.Thm_P2M_GlobalTheory_RingBasics_ker___57e69c1ed634


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.ActLaws
theorem _root_.solution (g h : Per.Gq l) (x : Per.BdRp l) : Per.σDp (g * h) x = Per.σDp g (Per.σDp h x) :=
  bdRp_ext_pt (Per.extP (Per.σA (g * h))) (GlobalTheory.RingBasics.ker_σ (g * h)) (Per.σDp (g * h)) ((Per.σDp g).comp (Per.σDp h))
    (GlobalTheory.RingIface.sigDp_alg l (g * h))
    (fun r => by
      rw [RingHom.comp_apply, GlobalTheory.RingIface.sigDp_alg, GlobalTheory.RingIface.sigDp_alg,
        awayMap_comp₂ _ _ _ (GlobalTheory.RingBasics.σA_mul g h)]) x
end GlobalTheory.MemLoc.ActLaws
