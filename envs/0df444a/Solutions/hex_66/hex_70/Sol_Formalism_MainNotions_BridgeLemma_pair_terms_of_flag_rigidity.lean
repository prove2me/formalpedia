-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.pair_terms_of_flag_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:15.529898+00:00
-- url     : https://prove2.me/submissions/4188c18a-d79b-4aa9-9311-250c1ca07b83

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_3e.hex_36.Thm_Formalism_MainNotions_BridgeLemma_r_sameFlag_of_inS
import Theorems.hex_6b.hex_27.Thm_Formalism_MainNotions_BridgeLemma_r_G_zero
import Theorems.hex_37.hex_5d.Thm_Formalism_MainNotions_BridgeLemma_r_rS_pos
import Theorems.hex_6b.hex_a8.Thm_Formalism_MainNotions_BridgeLemma_r_inS_of_isId
import Theorems.hex_59.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_r_Gterm_zero
import Theorems.hex_85.hex_17.Thm_Formalism_MainNotions_BridgeLemma_one_le_s_zero_of_nonzero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat Module
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hR : FrobeniusProjectedBounds.Hyp D large₂ C' Cl Cg cb Cu cT CT C0 → FlagRigid D X) :
    FrobeniusProjectedBounds.IntegralityFromMetric D large₂ X C' Cl Cg cb Cu cT CT C0 := by
  classical
  rintro ⟨h1, h8, h9⟩ hH u
  have hr := r_rS_pos hH
  have c2 : ∀ t : D.s.Term u u, D.s.isId t → D.s.inS t := fun t h => r_inS_of_isId X t h
  have cS : ∀ t : D.s.Term u u, D.s.inS t → FrobeniusProjectedBounds.SameFlag (X.fl t) (X.fl' t) :=
    fun t h => r_sameFlag_of_inS ((X.inS_iff t).1 h)
  have c4 := hR hH u
  have c3 : ∀ t : D.s.Term u u, D.s.inS t → D.s.relevant t → D.s.isId t := fun t h => c4 t (cS t h)
  have c5 := h8 hH u u
  set a : D.s.Term u u → (D.s.Cu u →L[ℂ] D.s.Cu u) := fun t => D.s.aTerm u u t with ha'
  refine ⟨?_, c2, c3, c4, c5, fun t h => r_Gterm_zero (X := X) t (r_G_zero _ _ (cS t h) hr), ?_,
    fun p g1 _ => one_le_s_zero_of_nonzero X p g1⟩
  · have i1 : ({t | D.s.inS t} : Set (D.s.Term u u)).indicator a =
        ({t | D.s.isId t} : Set (D.s.Term u u)).indicator a := by
      funext t
      by_cases hi : D.s.isId t
      · simp [Set.indicator, hi, c2 t hi]
      · by_cases hS : D.s.inS t
        · have hr : ¬ D.s.relevant t := fun hr => hi (c3 t hS hr)
          simp [Set.indicator, hi, hS, ha', c5 t hr]
        · simp [Set.indicator, hi, hS]
    refine (hasSum_subtype_iff_indicator (s := {t | D.s.inS t}) (f := a)).2 ?_
    rw [i1]
    exact (hasSum_subtype_iff_indicator (s := {t | D.s.isId t}) (f := a)).1 (h9 hH u)
  · unfold FrobeniusProjectedBounds.Kpp KOf
    have e := tsum_subtype {t : D.s.Term u u | D.s.relevant t ∧ D.s.Gterm t = 0 ∧
      ¬ FrobeniusProjectedBounds.SameFlag (X.fl t) (X.fl' t)} a
    have e' := tsum_subtype {t : D.s.Term u u | D.s.Gterm t = 0 ∧ ¬ D.s.isId t} a
    refine e.trans (Eq.trans ?_ e'.symm)
    congr 1
    funext t
    by_cases hrel : D.s.relevant t
    · have hiff : FrobeniusProjectedBounds.SameFlag (X.fl t) (X.fl' t) ↔ D.s.isId t :=
        ⟨fun h => c4 t h hrel, fun h => cS t (c2 t h)⟩
      simp [Set.indicator, hrel, hiff]
    · have h0 : a t = 0 := c5 t hrel
      simp [Set.indicator, hrel, h0]
end Formalism.MainNotions.BridgeLemma
