-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.window_holds_even_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:29:20.123439+00:00
-- url     : https://prove2.me/submissions/bd4c4fb5-ed57-4f17-aa56-89cc6427071a

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_7b.hex_44.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_add_mul_alt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution : RowsEvenTopsInWindow := by
  intro n' r _ Fr L₁ N₁ hV hn hr s l hl
  have hall : ∀ y ∈ evensBefore Fr s, (s - (r : ℤ) * n' ≤ y ∧ y < s) ∧ posOf n' y ∈ Fr.TT ∧ Even y := by
    intro y hy
    unfold evensBefore at hy
    rw [List.mem_reverse, Finset.mem_sort, Finset.mem_filter, Finset.mem_Ico] at hy
    exact hy
  obtain ⟨heT, heE⟩ := hV.2.2.2.2.1 0 0 (by omega)
  have hn0 : (0 : ℤ) < (n' : ℤ) := by exact_mod_cast NeZero.pos n'
  have hnE : Even (n' : ℤ) := (Int.even_coe_nat n').mpr hn
  have hd := Int.emod_def (Fr.fr 0 0 - (s - (r : ℤ) * n')) (n' : ℤ)
  have h0 := Int.emod_nonneg (Fr.fr 0 0 - (s - (r : ℤ) * n')) hn0.ne'
  have h1 := Int.emod_lt_of_pos (Fr.fr 0 0 - (s - (r : ℤ) * n')) hn0
  rw [hd] at h0 h1
  generalize (Fr.fr 0 0 - (s - (r : ℤ) * n')) / (n' : ℤ) = q at h0 h1
  have hlen : l < (evensBefore Fr s).length := by
    unfold evensBefore
    rw [List.length_reverse, Finset.length_sort]
    refine lt_of_lt_of_le hl ?_
    calc r = (Finset.range r).card := (Finset.card_range r).symm
      _ ≤ _ := Finset.card_le_card_of_injOn (fun i : ℕ => Fr.fr 0 0 + (n' : ℤ) * ((i : ℤ) - q)) ?_ ?_
    · intro i hi
      have hi' : i < r := by simpa using hi
      have hi0 : (0 : ℤ) ≤ (n' : ℤ) * (i : ℤ) := by positivity
      have hi1 : (n' : ℤ) * ((i : ℤ) + 1) ≤ (n' : ℤ) * (r : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hi') hn0.le
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico]
      refine ⟨⟨by linarith, by linarith⟩, ?_, heE.add (hnE.mul_right _)⟩
      rw [posOf_add_mul_alt]
      exact heT
    · intro i _ j _ hij
      have h2 : (n' : ℤ) * ((i : ℤ) - q) = (n' : ℤ) * ((j : ℤ) - q) := by
        have h3 : Fr.fr 0 0 + (n' : ℤ) * ((i : ℤ) - q) = Fr.fr 0 0 + (n' : ℤ) * ((j : ℤ) - q) := hij
        linarith
      have h4 := mul_left_cancel₀ hn0.ne' h2
      have h5 : (i : ℤ) = j := by linarith
      exact_mod_cast h5
  have hmem : Arow Fr s l ∈ evensBefore Fr s := by
    unfold Arow
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen
  obtain ⟨⟨_, h6⟩, h7, h8⟩ := hall _ hmem
  exact ⟨h8, h7, h6⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
