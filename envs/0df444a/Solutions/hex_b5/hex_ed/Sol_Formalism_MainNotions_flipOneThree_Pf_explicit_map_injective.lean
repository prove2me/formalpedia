-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.explicit_map_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:32:57.883476+00:00
-- url     : https://prove2.me/submissions/121f34e5-b29b-4b7e-9c4a-b6e08ca64b34

import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
import Definitions.hex_47.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ExplicitMapOntoTwoLetterSpace
import Theorems.hex_72.hex_15.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_sumToIter_rename_inr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_db.Thm_Formalism_MainNotions_flipOneThree_Pf_ShapeCovering_signed_minors_alg_independent
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : ExplicitMapInjective := by
  intro K _ m hm
  let Φ1 : PolXY K (m + 1) →ₐ[K] MvPolynomial (Fin (m + 1) ⊕ (Fin (m + 1) × Fin (m + 1))) K :=
    aeval (Sum.elim (fun i => X (Sum.inl i)) (fun i => rename Sum.inr (covY K m i)))
  let e : Fin (m + 1) ⊕ (Fin (m + 1) × Fin (m + 1)) → Bool × (Fin (m + 1) × Fin (m + 1)) :=
    Sum.elim (fun i => (true, (i, 0))) (fun v => (false, v))
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h
    · simp only [e, Sum.elim_inl, Prod.mk.injEq, true_and, and_true] at h
      rw [h]
    · simp [e] at h
    · simp [e] at h
    · simp only [e, Sum.elim_inr, Prod.mk.injEq, true_and] at h
      rw [h]
  have hfac : PsiXY K m = (rename e).comp Φ1 := by
    apply algHom_ext
    rintro (i | i)
    · simp [PsiXY, Φ1, e]
    · simp only [PsiXY, Φ1, aeval_X, Sum.elim_inr, AlgHom.comp_apply, rename_rename]
      rfl
  have hφ : Function.Injective (aeval (covY K m) : MvPolynomial (Fin (m + 1)) K →ₐ[K] _) :=
    ShapeCovering.signed_minors_alg_independent K m hm
  have hcomm : (sumRingEquiv K (Fin (m + 1)) (Fin (m + 1) × Fin (m + 1))).toRingHom.comp Φ1.toRingHom =
      (map (aeval (covY K m) : MvPolynomial (Fin (m + 1)) K →ₐ[K] _).toRingHom).comp
        (sumRingEquiv K (Fin (m + 1)) (Fin (m + 1))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Φ1, sumRingEquiv_C]
    · rintro (i | i)
      · simp [Φ1, sumRingEquiv_X_inl]
      · simp [Φ1, ta_sumToIter_rename_inr, sumRingEquiv_X_inr]
  have h1 : Function.Injective Φ1 := by
    intro f1 f2 h
    have h2 := DFunLike.congr_fun hcomm f1
    have h3 := DFunLike.congr_fun hcomm f2
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe] at h2 h3
    rw [h, h3] at h2
    have h4 := map_injective _ hφ h2
    exact ((sumRingEquiv K (Fin (m + 1)) (Fin (m + 1))).injective h4).symm
  rw [hfac]
  exact (rename_injective e he).comp h1
end Formalism.MainNotions.flipOneThree.Pf
