-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.segPairs_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:56:59.582068+00:00
-- url     : https://prove2.me/submissions/1974d1bc-02d7-421d-ab25-58264dd49bf4

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_e9.hex_3c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_strictMono
import Theorems.hex_bb.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_mem
import Theorems.hex_08.hex_20.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_deg_unique
import Theorems.hex_6b.hex_cd.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_zero_of_deg
import Theorems.hex_fb.hex_30.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_nonneg_of_vec
import Theorems.hex_0e.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_vec
import Theorems.hex_47.hex_e6.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_W_even
import Theorems.hex_72.hex_2a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_sat_iff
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hB1 : Formalism.MainNotions.CovariantDegrees.RotatedSumBound D) [NeZero r] {K : ℕ} [NeZero K] (L₁ N₁ : ℕ)
    (hV : F.Valid L₁ N₁) (hK : segN F j + r ≤ K) (m : ℤ → ℤ) (hm : ∀ x, 0 ≤ m x) (th o : ℤ → ℝ)
    (b' b'' : Fin (segN F j) → ℕ) (P1 : PPath r (segN F j) (segLL F j) b')
    (P2 : PPath K (segN F j) (segLL F j) b'') :
    (P1.mu, P2.mu) ∈ segPairs F j K m th o ↔
      ((P1.mu, P2.mu) ∈ segPPB F j K m th (b' + b'') ∧ ordOK F j o b' b'') := by
  constructor
  · rintro ⟨c', c'', ⟨Q1, h1⟩, ⟨Q2, h2⟩, hcond⟩
    have e1 : c' = b' := comb_deg_unique Q1 P1 h1
    have e2 : c'' = b'' := comb_deg_unique Q2 P2 h2
    subst e1
    subst e2
    simp only at hcond
    refine ⟨⟨?_, ?_⟩, fun i => ⟨(hcond i).1, fun hW => ⟨fun he => (((hcond i).2 hW).1 he).2,
      fun he => (((hcond i).2 hW).2.1 he).2⟩⟩⟩
    · refine (hB1 (segN F j) r K (segLL F j) (c' + c'') hK P1.mu P2.mu).mpr
        ⟨c', c'', fun i => rfl, ⟨P1, rfl⟩, ⟨P2, rfl⟩, fun i => ?_⟩
      unfold CondC
      by_cases hW : F.IsW j (segE F j i)
      · have hWl : ∀ l : Fin (segN F j), l.val ≤ i.val → F.IsW j (segE F j l) := by
          intro l hl
          exact le_trans ((segE_strictMono F j).monotone (Fin.le_def.mpr hl)) hW
        have hev : (segLL F j).vec i = true :=
          (comb_vec F j i).mpr (comb_W_even F j hV _ (segE_mem F j i) hW)
        rw [if_pos hev]
        have z : P2.mu i.succ = 0 := comb_zero_of_deg P2 i.succ (fun l hl => (hcond l).1 (hWl l (by
          have h3 : l.val < i.val + 1 := hl
          omega)))
        have nn := comb_nonneg_of_vec P1 i.castSucc (fun l hl =>
          (comb_vec F j l).mpr (comb_W_even F j hV _ (segE_mem F j l) (hWl l (by
            have h3 : l.val < i.val := hl
            omega)))) (lastIdx r)
        rw [z]
        exact nn
      · obtain ⟨cE, cO, -⟩ := (hcond i).2 hW
        have hm' := hm (segE F j i)
        by_cases he : Even (segE F j i)
        · rw [if_pos ((comb_vec F j i).mpr he)]
          have := (cE he).1
          linarith
        · rw [if_neg (fun h => he ((comb_vec F j i).mp h))]
          have := (cO he).1
          linarith
    · refine (comb_sat_iff F j m th P1.mu P2.mu).mpr fun i hW => ?_
      obtain ⟨cE, cO, cR⟩ := (hcond i).2 hW
      exact ⟨fun he => (cE he).1, fun he => (cO he).1, cR⟩
  · rintro ⟨⟨-, hsat⟩, hord⟩
    have hs := (comb_sat_iff F j m th P1.mu P2.mu).mp hsat
    refine ⟨b', b'', ⟨P1, rfl⟩, ⟨P2, rfl⟩, fun i => ⟨(hord i).1, fun hW => ?_⟩⟩
    obtain ⟨cE, cO, cR⟩ := hs i hW
    exact ⟨fun he => ⟨cE he, ((hord i).2 hW).1 he⟩, fun he => ⟨cO he, ((hord i).2 hW).2 he⟩, cR⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
