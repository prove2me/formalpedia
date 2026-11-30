-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.be_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:14:43.975161+00:00
-- url     : https://prove2.me/submissions/89f68c71-3f0b-43fd-b327-d42285276297

import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
import Theorems.hex_15.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_closed
import Theorems.hex_af.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_cont_of
import Theorems.hex_a1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_G
import Theorems.hex_8d.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_uw_closed
import Theorems.hex_52.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_n_closed
import Theorems.hex_08.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_psi_cont
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_UN
import Theorems.hex_3f.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_inv_eq
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_mul
import Theorems.hex_4e.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_n_gv
import Theorems.hex_3c.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sig_mul
import Theorems.hex_02.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_uw_gv
import Theorems.hex_ab.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_uw_inv_mem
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (X : SigData k r) (v : X.Hs) :
    AEStronglyMeasurable (fun y : Mt k r => beOp D X (X.σ (Matrix.of y) X.w) v) D.μG := by
  have sW := (⟨fun K hK => D.haarW.finite_compact K hK⟩ : IsFiniteMeasureOnCompacts D.μW)
  have sN := (⟨fun K hK => D.haarN.finite_compact K hK⟩ : IsFiniteMeasureOnCompacts D.μN)
  have sG := (⟨fun K hK => D.haarG.finite_compact K hK⟩ : IsFiniteMeasureOnCompacts D.μG)
  set S3 : Set (Mt k r × (Mt k r × Mt k r)) := {z | Matrix.of z.1 ∈ GV k r ∧
    Matrix.of z.2.1 ∈ UWset k r D.z ∧ Matrix.of z.2.2 ∈ Nset k r} with hS3
  have hS3c : IsClosed S3 :=
    IsClosed.inter (gv_closed.preimage (cont_of.comp continuous_fst))
      (IsClosed.inter ((uw_closed D.z).preimage (cont_of.comp (continuous_fst.comp continuous_snd)))
        (n_closed.preimage (cont_of.comp (continuous_snd.comp continuous_snd))))
  have hae : ∀ᵐ z ∂(D.μG.prod (D.μW.prod D.μN)), z ∈ S3 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_G D),
      Measure.quasiMeasurePreserving_snd.ae (ae_UN D)] with z h1 h2
    exact ⟨h1, h2.1, h2.2⟩
  set G : Mt k r × (Mt k r × Mt k r) → (Wp →L[ℂ] Wp) := fun z =>
    (⟪v, X.σ (Matrix.of z.2.2 * Matrix.of z.2.1 * Matrix.of z.1) X.w⟫_ℂ *
      star (psiD D (Matrix.of z.2.2))) • D.π (Hpk k r * (Matrix.of z.2.1)ᴴ * Hpk k r) with hG
  have hGc : ContinuousOn G S3 := by
    have hm : Continuous (fun z : Mt k r × (Mt k r × Mt k r) =>
        (Matrix.of z.2.2 * Matrix.of z.2.1 * Matrix.of z.1 : Mat k r)) :=
      ((cont_of.comp (continuous_snd.comp continuous_snd)).matrix_mul
        (cont_of.comp (continuous_fst.comp continuous_snd))).matrix_mul (cont_of.comp continuous_fst)
    have c1 : ContinuousOn (fun z : Mt k r × (Mt k r × Mt k r) =>
        X.σ (Matrix.of z.2.2 * Matrix.of z.2.1 * Matrix.of z.1) X.w) S3 :=
      (X.rep.2.2 X.w).comp hm.continuousOn fun z hz => gv_mul (gv_mul (n_gv hz.2.2) (uw_gv hz.2.1)) hz.1
    have c2 : Continuous (fun z : Mt k r × (Mt k r × Mt k r) => star (psiD D (Matrix.of z.2.2))) :=
      continuous_star.comp ((psi_cont D.z).comp (cont_of.comp (continuous_snd.comp continuous_snd)))
    have hi : Continuous (fun z : Mt k r × (Mt k r × Mt k r) => Hpk k r * (Matrix.of z.2.1 : Mat k r)ᴴ * Hpk k r) :=
      (continuous_const.matrix_mul (cont_of.comp (continuous_fst.comp continuous_snd)).matrix_conjTranspose).matrix_mul
        continuous_const
    have c3 : ContinuousOn (fun z : Mt k r × (Mt k r × Mt k r) => D.π (Hpk k r * (Matrix.of z.2.1)ᴴ * Hpk k r)) S3 :=
      D.π_cont.comp hi.continuousOn fun z hz => by
        have := uw_inv_mem hz.2.1
        rwa [gv_inv_eq (uw_gv hz.2.1)] at this
    exact ((continuousOn_const.inner c1).mul c2.continuousOn).smul c3
  have hGm : AEStronglyMeasurable G (D.μG.prod (D.μW.prod D.μN)) := by
    have h := ContinuousOn.aestronglyMeasurable (μ := D.μG.prod (D.μW.prod D.μN)) hGc hS3c.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at h
  have hFm : AEStronglyMeasurable (fun z : Mt k r × (Mt k r × Mt k r) =>
      beInt D X (X.σ (Matrix.of z.1) X.w) v z.2) (D.μG.prod (D.μW.prod D.μN)) := by
    refine hGm.congr ?_
    filter_upwards [hae] with z hz
    have hs : Matrix.of z.2.2 * Matrix.of z.2.1 ∈ GV k r := gv_mul (n_gv hz.2.2) (uw_gv hz.2.1)
    simp only [hG, beInt, mc]
    rw [sig_mul X hs hz.1, ContinuousLinearMap.comp_apply, gv_inv_eq (uw_gv hz.2.1)]
  exact hFm.integral_prod_right'
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
