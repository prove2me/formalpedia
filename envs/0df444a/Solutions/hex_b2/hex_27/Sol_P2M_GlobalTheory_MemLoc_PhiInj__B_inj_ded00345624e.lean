-- Prove2me | solution 1 for P2M_GlobalTheory_MemLoc_PhiInj__B_inj_ded00345624e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:53:56.271156+00:00
-- url     : https://prove2.me/submissions/bb44b932-bc42-442c-a6c5-4cc3e2e454af

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic
import Definitions.hex_6b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjective
import Definitions.hex_c2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineXiPowSaturatedQuotientCompleteStatement
import Definitions.hex_19.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsFieldStatement
import Definitions.hex_04.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlusStatement
import Definitions.hex_16.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApproxStatement
import Definitions.hex_a9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjectiveStatement
import Definitions.hex_62.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveBcrisToBdRStatement
import Definitions.hex_59.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisMembershipSpanIffStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanPairPowSucc
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Theorems.hex_03.hex_02.Thm_P2M_GlobalTheory_MemLoc_PhiInj__B_alg_721066900679
import Theorems.hex_47.hex_1e.Thm_GlobalTheory_MemLoc_PhiInj_phiA_injective
import Theorems.hex_a6.hex_a1.Thm_GlobalTheory_MemLoc_PhiInj_algebraMap_acris_bcris_injective
import Theorems.hex_42.hex_66.Thm_CrisRootNeOne_Bridge_CrisLoc_exists_root_ne_one
import Theorems.hex_ad.hex_30.Thm_GlobalTheory_CrisLoc_exists_mul_pow_eq
import Theorems.hex_1b.hex_92.Thm_GlobalTheory_CrisLoc_exists_root_ne_one
import Theorems.hex_6d.hex_3f.Thm_GlobalTheory_CrisLoc_unit_of_root
import Theorems.hex_65.hex_09.Thm_MulPowEq_Bridge_CrisLoc_exists_mul_pow_eq
import Theorems.hex_85.hex_af.Thm_UnitOfRootAlt_Bridge_CrisLoc_unit_of_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiInj
variable (l : ℕ) [Fact l.Prime]
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
namespace GlobalTheory.MemLoc.PhiInj
theorem _root_.solution : Function.Injective (Per.φB l) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨e, he, hne⟩ := GlobalTheory.CrisLoc.exists_root_ne_one l
  obtain ⟨n, x, h⟩ := GlobalTheory.CrisLoc.exists_mul_pow_eq l e he hne b
  have h1 := congrArg (Per.φB l) h
  rw [map_mul, hb, zero_mul, φB_alg, ← map_zero (algebraMap (Per.Acris l) (Per.Bcris l)),
    ← map_zero (phiA l)] at h1
  have h2 := phiA_injective l (algebraMap_acris_bcris_injective l h1)
  rw [← h2, map_zero] at h
  exact ((GlobalTheory.CrisLoc.unit_of_root l e he hne).pow n).mul_left_eq_zero.1 h
end GlobalTheory.MemLoc.PhiInj
