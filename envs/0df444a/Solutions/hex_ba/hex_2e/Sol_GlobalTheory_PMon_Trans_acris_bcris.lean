-- Prove2me | solution 1 for GlobalTheory.PMon.Trans.acris_bcris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:23:30.219863+00:00
-- url     : https://prove2.me/submissions/a43ef920-c152-4850-9dc6-1df09cb309dc

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZero
import Definitions.hex_85.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisMulEqZeroStatement
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ca.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TmSubOneNeZeroPt
import Theorems.hex_2b.hex_2a.Thm_GlobalTheory_PMon_Trans_map_prod_ne_zero_pt
import Theorems.hex_3c.hex_61.Thm_CrisGeneratorAlgebra_Bridge_zB_alg
import Theorems.hex_42.hex_66.Thm_CrisRootNeOne_Bridge_CrisLoc_exists_root_ne_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_18.hex_78.Thm_GlobalTheory_CrisLoc_exists_pow_mul_eq_zero
import Theorems.hex_1b.hex_92.Thm_GlobalTheory_CrisLoc_exists_root_ne_one
import Theorems.hex_b8.hex_03.Thm_GlobalTheory_RingIface_zB_alg
import Theorems.hex_09.hex_04.Thm_GlobalTheory_T_acris_eq_zero_or_eq_zero_of_mul_eq_zero
import Theorems.hex_fe.hex_60.Thm_P2M_GlobalTheory_CrisMaps__B_phiA_df6bd559ca39
import Theorems.hex_53.hex_05.Thm_PowMulEqZero_Bridge_CrisLoc_exists_pow_mul_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
namespace GlobalTheory.PMon.Trans
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], Function.Injective (algebraMap (Formalism.Per.Acris l) (Formalism.Per.Bcris l)) ∧ (∀ x : Formalism.Per.Acris l, Formalism.Per.φB l (algebraMap (Formalism.Per.Acris l) (Formalism.Per.Bcris l) x) = algebraMap (Formalism.Per.Acris l) (Formalism.Per.Bcris l) (φc l x)) ∧ ∀ c : ℤ_[l], algebraMap (Formalism.Per.Acris l) (Formalism.Per.Bcris l) (zc l c) = Formalism.Per.zB l c := by
  intro l _
  refine ⟨?_, fun x => GlobalTheory.CrisMaps.φB_phiA l x, fun c => (GlobalTheory.RingIface.zB_alg l c).symm⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨e, he, hne⟩ := GlobalTheory.CrisLoc.exists_root_ne_one l
  obtain ⟨n, h⟩ := GlobalTheory.CrisLoc.exists_pow_mul_eq_zero l e he hne hx
  refine (GlobalTheory.T.acris_eq_zero_or_eq_zero_of_mul_eq_zero l _ _ h).resolve_left ?_
  have h1 := GlobalTheory.PMon.Trans.map_prod_ne_zero_pt l (List.replicate n e)
    fun e' he' => (List.eq_of_mem_replicate he').symm ▸ hne
  rwa [List.map_replicate, List.prod_replicate, map_pow] at h1
end GlobalTheory.PMon.Trans
