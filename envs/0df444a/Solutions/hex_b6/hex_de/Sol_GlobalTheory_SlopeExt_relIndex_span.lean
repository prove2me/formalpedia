-- Prove2me | solution 1 for GlobalTheory.SlopeExt.relIndex_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:46:02.863942+00:00
-- url     : https://prove2.me/submissions/ba2f72d9-8f99-410b-8fd9-80ff9a504bb5

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_ba.hex_2e.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GoodBadCut
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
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
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeExt
namespace GlobalTheory.SlopeExt
theorem _root_.solution {R S M W : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]
    (l : M →ₗ[R] W) {j : ℕ} (e : Fin j → M) (he : LinearIndependent S fun k => l (e k)) (m : R)
    (hm : ∀ x : M, m • x = 0 → x = 0) (hme : ∀ x : M, m • x ∈ Submodule.span R (Set.range e)) :
    (Submodule.span S (Set.range fun k => l (e k))).toAddSubgroup.relIndex
        (Submodule.span S (Set.range l)).toAddSubgroup =
      Nat.card (S ⊗[R] (M ⧸ Submodule.span R (Set.range e))) := by
  set N := Submodule.span R (Set.range e) with hN
  set θ := l.liftBaseChange S with hθ
  have hP : N.baseChange S = Submodule.span S (Set.range fun k => (1 : S) ⊗ₜ[R] e k) := by
    rw [hN, Submodule.baseChange_span, ← Set.range_comp]; rfl
  have hmz : ∀ z : S ⊗[R] M, m • z ∈ N.baseChange S := fun z => by
    induction z with
    | zero => simp
    | tmul a x => rw [← tmul_smul]; exact Submodule.tmul_mem_baseChange_of_mem a (hme x)
    | add x y hx hy => rw [smul_add]; exact add_mem hx hy
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h1 := hmz z
    rw [hP, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨a, ha⟩ := h1
    have h2 : ∑ k, a k • l (e k) = 0 := by
      have := congrArg θ ha
      rw [LinearMap.map_smul_of_tower, hz, smul_zero, map_sum] at this
      simpa [hθ] using this
    have h3 := Fintype.linearIndependent_iff.1 he a h2
    have h4 : m • z = 0 := by rw [← ha]; simp [h3]
    have h5 : Function.Injective ((m • LinearMap.id : M →ₗ[R] M).lTensor S) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ ((injective_iff_map_eq_zero _).2 hm)
    apply h5
    simpa using h4
  have e1 : (Submodule.span S (Set.range fun k => l (e k))).toAddSubgroup =
      (N.baseChange S).toAddSubgroup.map (θ : S ⊗[R] M →+ W) := by
    rw [← Submodule.map_toAddSubgroup, hP, Submodule.map_span, ← Set.range_comp]
    congr 3
    funext k; simp [hθ]
  have e2 : (Submodule.span S (Set.range l)).toAddSubgroup =
      (⊤ : AddSubgroup (S ⊗[R] M)).map (θ : S ⊗[R] M →+ W) := by
    rw [← Submodule.top_toAddSubgroup (R := S), ← Submodule.map_toAddSubgroup, Submodule.map_top, hθ,
      LinearMap.range_liftBaseChange]
    rfl
  rw [e1, e2, AddSubgroup.relIndex_map_map_of_injective (f := (θ : S ⊗[R] M →+ W)) _ _ hinj, AddSubgroup.relIndex_top_right,
    Nat.card_congr (TensorProduct.tensorQuotientEquiv S N).toEquiv]
  rfl
end GlobalTheory.SlopeExt
