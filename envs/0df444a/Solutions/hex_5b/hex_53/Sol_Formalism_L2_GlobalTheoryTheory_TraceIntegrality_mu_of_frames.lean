-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mu_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:15.552156+00:00
-- url     : https://prove2.me/submissions/eb7e82c3-4be9-438e-91ff-e2fae434f372

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_f8.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMuFrames
import Theorems.hex_ae.hex_ef.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_lidx_congr
import Theorems.hex_a6.hex_54.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_lidx_latOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_68.hex_b8.Thm_Formalism_LFunctionChainParameters_LLcv_log_covolume_slope_mu
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]
variable [IsTotallyComplex K]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (A : HLat K) (hA : A.Good) {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (F : FrameData A J) :
    (∀ v, 0 < (gramJ A F.e v).det.re) ∧ (Function.support fun p => vAdd (toH p) (F.Γ p).det).Finite ∧
    (Fintype.card J : ℝ) * A.mu = -(infPart (fun v => (gramJ A F.e v).det.re) + finPart fun p => (F.Γ p).det) := by
  classical
  set j := Fintype.card J with hj
  set eq := Fintype.equivFin J
  set e' : Fin j → A.V := fun a => F.e (eq.symm a) with he'
  have hli : LinearIndependent K e' := F.e.linearIndependent.comp _ eq.symm.injective
  have hrange : Set.range e' = Set.range F.e := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨eq a, by simp [he']⟩
  have hne : A.L ≠ ⊥ := by
    intro h
    have h2 := hA.2.2
    rw [h] at h2
    simp only [Submodule.bot_coe, Submodule.span_zero_singleton] at h2
    obtain ⟨i⟩ := (inferInstance : Nonempty J)
    have : F.e i ∈ (⊥ : Submodule K A.V) := h2 ▸ Submodule.mem_top
    exact F.e.ne_zero i ((Submodule.mem_bot K).1 this)
  have hsp : Submodule.span K (A.L : Set A.V) = Submodule.span K (Set.range e') := by
    rw [hA.2.2, hrange, F.e.span_eq]
  obtain ⟨hrk, -, hG, hsupp, hmu⟩ := Formalism.LFunctionChainParameters.LLcv.log_covolume_slope_mu K A.V A.ι A.b A.X hA.1 j e' A.L hli hA.2.1 hne hsp
  have hgram : ∀ v, (gramPl A.b A.X v e').det = (gramJ A F.e v).det := by
    intro v
    have : gramPl A.b A.X v e' = (gramJ A F.e v).submatrix eq.symm eq.symm := rfl
    rw [this, Matrix.det_submatrix_equiv_self]
  have hidx : ∀ p : FinPl K, (haveI := p.2.isPrime; lidx p.1 (Submodule.span (𝓞 K) (Set.range e')) A.L) =
      vAdd (toH p) (F.Γ p).det := by
    intro p
    rw [hrange]
    have h1 := lidx_congr (toH p) (A := latOf (K := K) F.e) (A' := latOf (K := K) F.e) rfl (F.loc p)
    have h2 := lidx_latOf (toH p) F.e F.e.linearIndependent (F.Γ p) (F.det_ne p)
    exact h1.trans h2
  refine ⟨fun v => by rw [← hgram]; exact (hG v).1, ?_, ?_⟩
  · refine hsupp.subset fun p hp => ?_
    simp only [Function.mem_support] at hp ⊢
    rw [hidx p]; exact hp
  · have hj0 : (j : ℝ) ≠ 0 := by
      have : 0 < j := Fintype.card_pos
      exact_mod_cast this.ne'
    show (j : ℝ) * muDef A.b A.X A.L = _
    rw [hmu, hrk]
    unfold Formalism.LFunctionChainParameters.LLcv.lcv Formalism.LFunctionChainParameters.LLcv.lcvInf Formalism.LFunctionChainParameters.LLcv.lcvFin infPart finPart ellP
    simp only [hgram, hidx]
    field_simp
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
