-- Prove2me | solution 1 for GlobalTheory.RedCharpoly.sameSS_iff_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:42.51512+00:00
-- url     : https://prove2.me/submissions/c5a62f26-056e-4886-bea3-7ea4298ff754

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
import Theorems.hex_cf.hex_69.Thm_GlobalTheory_RedCharpoly_sameFactors_iff
import Theorems.hex_5b.hex_00.Thm_GlobalTheory_RedCharpoly_single_smul_compat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly
variable {O k G : Type} [CommRing O] [CommRing k] [Algebra O k] [Group G]
namespace GlobalTheory.RedCharpoly
theorem _root_.solution (hk : Function.Surjective (algebraMap O k))
    {M W M' W' : Type} [AddCommGroup M] [Module O M] [AddCommGroup W] [Module k W]
    [AddCommGroup M'] [Module O M'] [AddCommGroup W'] [Module k W']
    (π : Representation O G M) (τ : Representation k G W) (e : M ≃+ W)
    (hg : ∀ g x, e (π g x) = τ g (e x)) (hs : ∀ (a : O) x, e (a • x) = algebraMap O k a • e x)
    (π' : Representation O G M') (τ' : Representation k G W') (e' : M' ≃+ W')
    (hg' : ∀ g x, e' (π' g x) = τ' g (e' x)) (hs' : ∀ (a : O) x, e' (a • x) = algebraMap O k a • e' x) :
    SameSS π π' ↔ SameSS τ τ' := by
  let E : π.asModule ≃+ τ.asModule := e
  let E' : π'.asModule ≃+ τ'.asModule := e'
  refine sameFactors_iff E E' (fun a => ?_) (fun b => ?_)
  · induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, fun x => by simp, fun x => by simp⟩
    | add a a' ha ha' =>
      obtain ⟨b, h1, h2⟩ := ha
      obtain ⟨b', h3, h4⟩ := ha'
      exact ⟨b + b', fun x => by rw [add_smul, add_smul, map_add, h1, h3],
        fun x => by rw [add_smul, add_smul, map_add, h2, h4]⟩
    | single g a => exact ⟨_, single_smul_compat π τ E hg hs g a, single_smul_compat π' τ' E' hg' hs' g a⟩
  · induction b using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, fun x => by simp, fun x => by simp⟩
    | add a a' ha ha' =>
      obtain ⟨b, h1, h2⟩ := ha
      obtain ⟨b', h3, h4⟩ := ha'
      exact ⟨b + b', fun x => by rw [add_smul, add_smul, map_add, h1, h3],
        fun x => by rw [add_smul, add_smul, map_add, h2, h4]⟩
    | single g b =>
      obtain ⟨a, rfl⟩ := hk b
      exact ⟨_, single_smul_compat π τ E hg hs g a, single_smul_compat π' τ' E' hg' hs' g a⟩
end GlobalTheory.RedCharpoly
