-- Prove2me | solution 1 for Formalism.BasicNotions.factXmDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:04:11.743028+00:00
-- url     : https://prove2.me/submissions/e21f46ed-d607-4824-8cbf-3957c81e03a7

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_9f.hex_94.Def_Formalism_ThetaLiftIndependence_FinalThetaLiftAMFKIndep
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_bf.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameCyclicGenerator
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_ac.hex_cb.Thm_Formalism_BasicNotions_factXm
import Theorems.hex_1f.hex_da.Thm_Formalism_BasicNotions_sig_family
import Theorems.hex_c9.hex_12.Thm_Formalism_BasicNotions_sig_sum
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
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
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField IsDedekindDomain
open Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (R : Ranks) (F : Type) [Field F] [NumberField F] [Algebra F E]
namespace Formalism.BasicNotions
theorem _root_.solution : FactXmDef R F E := by
  intro S
  have hXr : (S.X R.m).rank = R.N R.m := S.X_rank R.m le_rfl
  have hX'r : S.X'.rank = R.rankX' := S.X'_rank
  have hYr : (S.Y R.m).rank = R.rankX' := by rw [S.Y_rank R.m le_rfl]; rfl
  have hpos : 0 < R.rankX' := by unfold Ranks.rankX' Ranks.r; have := R.k_ge; omega
  have hNX : R.N R.m = R.rankX' + 1 := factXm R
  have hw : (Matrix.of fun i j => (S.X R.m).hT (S.iX' (S.X'.frame i)) (S.iX' (S.X'.frame j))) =
      S.X'.gram := by
    ext i j; exact S.iX'_isom _ _
  have hw2 : (Matrix.of fun i j => (S.Y R.m).hT (S.eYm (S.X'.frame i)) (S.eYm (S.X'.frame j))) =
      S.X'.gram := by
    ext i j; exact S.eYm_isom _ _
  have hs' : ∀ τ, (S.X'.sig τ).1 + (S.X'.sig τ).2 = R.rankX' := fun τ => by
    rw [sig_sum _ S.X'_sig τ, hX'r]
  have key : ∀ τ : E →+* ℂ, ((S.X R.m).sig τ = (R.N R.m, 0) → S.X'.sig τ = (R.rankX', 0)) ∧
      ((S.X R.m).sig τ = (0, R.N R.m) → S.X'.sig τ = (0, R.rankX')) := by
    intro τ
    have hτ : ∀ a, τ (star a) = starRingEnd ℂ (τ a) := S.cm.cmUnram.2.1 τ
    have hsX' := S.X'_sig τ
    rw [← hw] at hsX'
    have h3 := hs' τ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hsX := S.X_sig R.m τ
      rw [h] at hsX
      have k1 := (sig_family (S.X R.m) τ hτ _ hsX' hsX).2
      rw [hXr] at k1
      simp only at k1
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    · have hsX := S.X_sig R.m τ
      rw [h] at hsX
      have k1 := (sig_family (S.X R.m) τ hτ _ hsX' hsX).1
      rw [hXr] at k1
      simp only at k1
      exact Prod.ext (by simp only; omega) (by simp only; omega)
  have keyY : ∀ τ : E →+* ℂ, (S.Y R.m).sig τ = S.X'.sig τ := by
    intro τ
    have hτ : ∀ a, τ (star a) = starRingEnd ℂ (τ a) := S.cm.cmUnram.2.1 τ
    have hsX' := S.X'_sig τ
    rw [← hw2] at hsX'
    have k := sig_family (S.Y R.m) τ hτ _ hsX' (S.Y_sig R.m τ)
    have h3 := hs' τ
    have h4 := sig_sum _ (S.Y_sig R.m) τ
    rw [hYr] at k h4
    exact Prod.ext (by omega) (by omega)
  have hX'def : S.X'.IsDefinite := by
    intro τ
    rw [hX'r]
    rcases S.X_def R.m le_rfl τ with h | h
    · rw [hXr] at h; exact Or.inl ((key τ).1 h)
    · rw [hXr] at h; exact Or.inr ((key τ).2 h)
  refine ⟨hX'def, fun τ => ?_, fun τ => ?_⟩
  · rw [keyY τ, hYr, ← hX'r]; exact hX'def τ
  · constructor
    · exact (key τ).1
    · intro h
      rcases S.X_def R.m le_rfl τ with h' | h'
      · rwa [hXr] at h'
      · rw [hXr] at h'
        have := (key τ).2 h'
        rw [h] at this
        simp only [Prod.mk.injEq] at this
        omega
end Formalism.BasicNotions
