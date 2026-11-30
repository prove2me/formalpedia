-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.lift_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:33:07.11502+00:00
-- url     : https://prove2.me/submissions/b14138dd-3108-4699-a3cc-e6a8805a9b76

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_58.hex_e5.Thm_Formalism_MainNotions_PlaneGram_Br_fM_inj
import Theorems.hex_61.hex_4e.Thm_Formalism_MainNotions_PlaneGram_Br_md_apply
import Theorems.hex_4c.hex_0b.Thm_Formalism_MainNotions_PlaneGram_Br_sum_single_inj
import Theorems.hex_5d.hex_8b.Thm_Formalism_MainNotions_PlaneGram_Br_liftVar_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution (mo : PlaneGramData.TL J Dt.nL r × Fin r →₀ ℕ) :
    rename (Prod.map (fM Dt) id) (∏ v ∈ mo.support, X (Dt.liftVar v) ^ Dt.liftExp mo v) =
      monomial ((toData Dt).liftE p (mo.mapDomain (Prod.map (gO Dt) (id : Fin r → Fin r)))) (1 : G.KK O) := by
  classical
  obtain ⟨h1, h2⟩ := sum_single_inj (fun v => Prod.map (fM Dt) (id : Fin r → Fin r) (Dt.liftVar v))
    (fun x y h => liftVar_inj Dt (fM_inj Dt h)) mo.support (Dt.liftExp mo)
  beta_reduce at h1 h2
  rw [map_prod]
  simp only [map_pow, rename_X]
  simp only [X_pow_eq_monomial]
  rw [← monomial_sum_one]
  refine congrArg (fun s => (monomial s) (1 : G.KK O)) ?_
  ext v
  obtain ⟨x, a⟩ := v
  rcases x with b | t | t | t
  · obtain ⟨j, l⟩ := b
    refine (h1 (⟨j, Sum.inl l⟩, a)).trans ?_
    show _ = (mo.mapDomain (Prod.map (gO Dt) (id : Fin r → Fin r))) (Sum.inl ⟨j, l⟩, a)
    rw [md_apply]
    show _ = mo (⟨j, Sum.inl l⟩, a)
    split_ifs with hs
    · rfl
    · exact (by simpa using hs : mo (⟨j, Sum.inl l⟩, a) = 0).symm
  · have hx : ((Sum.inr (Sum.inl t) : (toData Dt).ML), a) ∉ Set.range (fun v => Prod.map (fM Dt) (id : Fin r → Fin r) (Dt.liftVar v)) := by
      rintro ⟨⟨⟨j, l | m⟩, b⟩, h⟩ <;> simp [PlaneGramData.SignedChainData.liftVar, fM] at h
    rw [h2 _ hx]
    rfl
  · obtain ⟨j, m⟩ := t
    conv_lhs => rw [show ((Sum.inr (Sum.inr (Sum.inl (j, m))) : (toData Dt).ML), a) =
      Prod.map (fM Dt) (id : Fin r → Fin r) (Dt.liftVar (⟨zE J j, Sum.inr m⟩, a)) by
        simp [PlaneGramData.SignedChainData.liftVar, fM]]
    rw [h1]
    show _ = (mo.mapDomain (Prod.map (gO Dt) (id : Fin r → Fin r))) (Sum.inr (j, m), a) / (toData Dt).P p (j, m)
    rw [md_apply]
    show _ = mo (⟨zE J j, Sum.inr m⟩, a) / p ^ Dt.gP (zE J j) m
    split_ifs with hs
    · rfl
    · rw [(by simpa using hs : mo (⟨zE J j, Sum.inr m⟩, a) = 0)]
      simp
  · have hx : ((Sum.inr (Sum.inr (Sum.inr t)) : (toData Dt).ML), a) ∉ Set.range (fun v => Prod.map (fM Dt) (id : Fin r → Fin r) (Dt.liftVar v)) := by
      rintro ⟨⟨⟨j, l | m⟩, b⟩, h⟩ <;> simp [PlaneGramData.SignedChainData.liftVar, fM] at h
    rw [h2 _ hx]
    rfl
end Formalism.MainNotions.PlaneGram.Br
