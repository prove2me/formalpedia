-- Prove2me | solution 1 for GlobalTheory.MemLoc.PhiInj.approx_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:27:16.68755+00:00
-- url     : https://prove2.me/submissions/4540bd51-6896-417e-821a-9204382a3f0f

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
import Theorems.hex_1a.hex_bd.Thm_GlobalTheory_FrobInj_pow_dvd_of_frob
import Theorems.hex_66.hex_7d.Thm_P2M_GlobalTheory_MemLoc_PhiInj__A_bijective_63728f7bf342
import Theorems.hex_91.hex_8f.Thm_GlobalTheory_MemLoc_PhiInj_exists_teich
import Theorems.hex_e0.hex_a8.Thm_GlobalTheory_MemLoc_PhiInj_acris0_le
import Theorems.hex_6d.hex_60.Thm_GlobalTheory_MemLoc_PhiInj_coe_phi0
import Theorems.hex_90.hex_4c.Thm_GlobalTheory_MemLoc_PhiInj_phiA_of
import Theorems.hex_61.hex_c7.Thm_CrisZeroLeAlt_Bridge_acris0_le
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_MemLoc_acris_basic
import Theorems.hex_b0.hex_29.Thm_GlobalTheory_MemLoc_ainf_isDomain_and_injective
import Theorems.hex_55.hex_b9.Thm_GlobalTheory_MemLoc_theta_eq_zero_iff_xi_dvd
import Theorems.hex_54.hex_7b.Thm_GlobalTheory_RingIface_acris0_le
import Theorems.hex_3c.hex_22.Thm_GlobalTheory_T_fontaineXi_pow_saturated_quotient_complete
import Theorems.hex_9a.hex_71.Thm_P2M_ExtensionAlgebra_Bridge_RingBasics_awayMap_algebraMap__a1e7f1bd96bd
import Theorems.hex_6c.hex_bc.Thm_P2M_GlobalTheory_RingBasics_awayMap_algebraMap__9f6d67525cf6
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiInj
variable (l : ℕ) [Fact l.Prime]
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
namespace GlobalTheory.MemLoc.PhiInj
theorem _root_.solution {e : Per.Fl l} (he : IsEps e) {q : Per.AinfP l} (hq : (l : Per.AinfP l) * q = 1)
    (x : Per.Acris l) (hx : phiA l x = 0) (k : ℕ) (s : Per.Acris0 l) (z : Per.Acris l)
    (hs : x = algebraMap (Per.Acris0 l) (Per.Acris l) s + (l : Per.Acris l) ^ k * z) :
    ∃ m ∈ Algebra.adjoin (Per.Ainf l) {algebraMap (Per.Ainf l) (Per.AinfP l) (xi e) * q},
      (s : Per.AinfP l) = (l : Per.AinfP l) ^ k * m := by
  obtain ⟨hd, -, hinj⟩ := ainf_isDomain_and_injective l
  obtain ⟨-, -, hdense, hdvd⟩ := acris_basic l
  obtain ⟨w, u, hw, hφw⟩ := exists_teich l (xi e)
  have hq' : algebraMap (Per.Ainf l) (Per.AinfP l) (l : Per.Ainf l) * q = 1 := by rwa [map_natCast]
  have hp : ∀ a : Per.Ainf l, (l : Per.Ainf l) * a = 0 → a = 0 := by
    intro a ha
    apply hinj
    have := congrArg (algebraMap (Per.Ainf l) (Per.AinfP l)) ha
    rw [map_mul, map_zero] at this
    rw [map_zero]
    linear_combination q * this - algebraMap (Per.Ainf l) (Per.AinfP l) a * hq'
  have hsat : ∀ a : Per.Ainf l, xi e ∣ (l : Per.Ainf l) * a → xi e ∣ a := by
    simpa using (GlobalTheory.T.fontaineXi_pow_saturated_quotient_complete l e he 1).1
  have hx0 : xi e ≠ 0 := by
    intro h
    have h1 := (theta_eq_zero_iff_xi_dvd l e he (mu e)).1 (by
      rw [mu, map_sub, map_one, WittVector.fontaineTheta_teichmuller, he.1, sub_self])
    rw [h, zero_dvd_iff, mu, sub_eq_zero] at h1
    have h2 : e = 1 := by simpa using congrArg (fun y : Per.Ainf l => y.coeff 0) h1
    apply he.2
    rw [h2, map_one, map_one]
  have hreg : ∀ b : Per.Ainf l, (l : Per.Ainf l) ∣ w * b → (l : Per.Ainf l) ∣ b := by
    rintro b ⟨c, hc⟩
    obtain ⟨d, hd⟩ := hsat (c + u * b) ⟨b, by linear_combination -hc - b * hw⟩
    exact ⟨d, mul_left_cancel₀ hx0 (by linear_combination hc + b * hw + (l : Per.Ainf l) * hd)⟩
  have hZ : algebraMap (Per.Ainf l) (Per.AinfP l) (xi e) * q =
      algebraMap (Per.Ainf l) (Per.AinfP l) w * q + algebraMap (Per.Ainf l) (Per.AinfP l) u := by
    rw [hw, map_add, map_mul]
    linear_combination algebraMap (Per.Ainf l) (Per.AinfP l) u * hq'
  have hM : Algebra.adjoin (Per.Ainf l) {algebraMap (Per.Ainf l) (Per.AinfP l) (xi e) * q} =
      Algebra.adjoin (Per.Ainf l) {algebraMap (Per.Ainf l) (Per.AinfP l) w * q} := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro _ rfl
      rw [hZ]
      exact add_mem (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ _)
    · rintro _ rfl
      rw [← sub_eq_iff_eq_add.2 hZ]
      exact sub_mem (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ _)
  have hle := acris0_le l he hq
  rw [hM] at hle ⊢
  have := GlobalTheory.FrobInj.pow_dvd_of_frob hq' hp hreg hinj l (Per.φA l) (φA_bijective l) (map_natCast _ _) hφw
    (Per.extP (Per.φA l)) (GlobalTheory.RingBasics.awayMap_algebraMap₂ _) k s (hle s) (fun r => by
      obtain ⟨s', z', rfl⟩ := hdense z r
      have h1 : (l : Per.Acris l) ^ r ∣
          algebraMap (Per.Acris0 l) (Per.Acris l) (phi0 l (s + (l : Per.Acris0 l) ^ k * s')) := by
        refine ⟨-((l : Per.Acris l) ^ k * phiA l z'), ?_⟩
        rw [hs] at hx
        rw [← phiA_of]
        simp only [map_add, map_mul, map_pow, map_natCast] at hx ⊢
        linear_combination hx
      obtain ⟨v, hv⟩ := (hdvd _ _).1 h1
      refine ⟨s', hle s', v, hle v, ?_⟩
      have h2 := congrArg Subtype.val hv
      rw [coe_phi0] at h2
      rw [map_natCast]
      simpa using h2)
  rwa [map_natCast] at this
end GlobalTheory.MemLoc.PhiInj
