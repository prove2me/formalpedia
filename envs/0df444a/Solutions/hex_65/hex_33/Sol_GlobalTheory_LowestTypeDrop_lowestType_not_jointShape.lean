-- Prove2me | solution 1 for GlobalTheory.LowestTypeDrop.lowestType_not_jointShape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:04:19.156154+00:00
-- url     : https://prove2.me/submissions/0d8e9d7e-b005-4e12-825c-f830c462cdde

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
import Theorems.hex_1a.hex_fb.Thm_GlobalTheory_LowestTypeDrop_bound_pos
import Theorems.hex_4b.hex_24.Thm_GlobalTheory_LowestTypeDrop_bound_neg
import Theorems.hex_f2.hex_f5.Thm_GlobalTheory_LowestTypeDrop_pad_length
import Theorems.hex_08.hex_ff.Thm_GlobalTheory_LowestTypeDrop_shape_lists
import Theorems.hex_19.hex_26.Thm_GlobalTheory_LowestTypeDrop_len_pos
import Theorems.hex_8b.hex_14.Thm_GlobalTheory_LowestTypeDrop_len_neg
import Theorems.hex_91.hex_aa.Thm_GlobalTheory_LowestTypeDrop_cPair_sub
import Theorems.hex_a4.hex_4e.Thm_GlobalTheory_LowestTypeDrop_block_bounds
import Theorems.hex_be.hex_e6.Thm_GlobalTheory_LowestTypeDrop_block_length
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_LowestTypeDrop_up_coset
import Theorems.hex_59.hex_6a.Thm_GlobalTheory_LowestTypeDrop_down_coset
import Theorems.hex_c3.hex_8e.Thm_GlobalTheory_LowestTypeDrop_up_strict
import Theorems.hex_86.hex_7c.Thm_GlobalTheory_LowestTypeDrop_down_strict
import Theorems.hex_ab.hex_82.Thm_GlobalTheory_LowestTypeDrop_entry_lamA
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop
namespace GlobalTheory.LowestTypeDrop
theorem _root_.solution : ∀ (t : ℕ) (al be ga de : List ℚ), HypA t al be ga de → ∀ i : ℕ, 1 ≤ i → (i ≤ al.length + de.length + t → i ≤ ga.length + be.length → ∀ μ', ¬ JointShape _ _ (al.length + de.length + t - i) (ga.length + be.length - i) (blattner (lamA al be ga de)) μ') ∧ (i ≤ al.length + de.length → i ≤ ga.length + be.length + t → ∀ μ', ¬ JointShape _ _ (al.length + de.length - i) (ga.length + be.length + t - i) (blattner (lamA al be ga de)) μ') ∧ ((¬ (∃ a, lamA al be ga de a = ((t : ℚ) + 1) / 2) ∨ ¬ (∃ a, lamA al be ga de a = -(((t : ℚ) + 1) / 2))) → i ≤ al.length + be.length → i ≤ ga.length + de.length → (∀ μ, ¬ JointShape (al.length + be.length - i) (ga.length + de.length - i) _ _ μ (blattner (lamA' t al be ga de))) ∧ ∀ μ, ¬ JointShape (al.length + be.length - i) (ga.length + de.length - i) _ _ μ (blattner (lamM' t al be ga de))) := by
  intro t al be ga de H i hi
  obtain ⟨ht, -, pal, pbe, pga, pde, -, hpos, hneg, hint, habs⟩ := H
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have nal : al.Nodup := pal.imp fun h => ne_of_gt h
  have nbe : be.Nodup := pbe.imp fun h => ne_of_gt h
  have nga : ga.Nodup := pga.imp fun h => ne_of_gt h
  have nde : de.Nodup := pde.imp fun h => ne_of_gt h
  have hbl := block_bounds t
  have hbll := block_length t
  have gal : ∀ e ∈ al, ((t : ℚ) + 1) / 2 ≤ e := fun e he => by
    have h1 := habs e (by simp [he]); rwa [abs_of_pos (hpos e (by simp [he]))] at h1
  have gga : ∀ e ∈ ga, ((t : ℚ) + 1) / 2 ≤ e := fun e he => by
    have h1 := habs e (by simp [he]); rwa [abs_of_pos (hpos e (by simp [he]))] at h1
  have gbe : ∀ e ∈ be, e ≤ -(((t : ℚ) + 1) / 2) := fun e he => by
    have h1 := habs e (by simp [he]); rw [abs_of_neg (hneg e (by simp [he]))] at h1; linarith
  have gde : ∀ e ∈ de, e ≤ -(((t : ℚ) + 1) / 2) := fun e he => by
    have h1 := habs e (by simp [he]); rw [abs_of_neg (hneg e (by simp [he]))] at h1; linarith
  have cal := fun e (he : e ∈ al) => up_coset _ e (hint e (by simp [he])) (gal e he)
  have cga := fun e (he : e ∈ ga) => up_coset _ e (hint e (by simp [he])) (gga e he)
  have cbe := fun e (he : e ∈ be) => down_coset t e (hint e (by simp [he])) (gbe e he)
  have cde := fun e (he : e ∈ de) => down_coset t e (hint e (by simp [he])) (gde e he)

  have lal : ∀ m, ((t : ℚ) + 1) / 2 ≤ m → ∀ e ∈ al, -m < e := fun m hm e he => by
    linarith [gal e he]
  have lga : ∀ m, ((t : ℚ) + 1) / 2 ≤ m → ∀ e ∈ ga, -m < e := fun m hm e he => by
    linarith [gga e he]
  have lbe : ∀ m, ((t : ℚ) + 1) / 2 ≤ m → ∀ e ∈ be, e < m := fun m hm e he => by
    linarith [gbe e he]
  have lde : ∀ m, ((t : ℚ) + 1) / 2 ≤ m → ∀ e ∈ de, e < m := fun m hm e he => by
    linarith [gde e he]
  have up : ∀ L : List ℚ, (∀ m, ((t : ℚ) + 1) / 2 ≤ m → ∀ e ∈ L, -m < e) →
      ∀ m, ((t : ℚ) + 1) / 2 ≤ m → ∀ e ∈ L ++ block t, -m < e := fun L hL m hm e he => by
    rcases List.mem_append.1 he with he | he
    · exact hL m hm e he
    · linarith [(hbl e he).1]
  have dn : ∀ L : List ℚ, (∀ m, ((t : ℚ) + 1) / 2 ≤ m → ∀ e ∈ L, e < m) →
      ∀ m, ((t : ℚ) + 1) / 2 ≤ m → ∀ e ∈ block t ++ L, e < m := fun L hL m hm e he => by
    rcases List.mem_append.1 he with he | he
    · linarith [(hbl e he).2]
    · exact hL m hm e he
  have m1 : ((t : ℚ) + 1) / 2 ≤ ((t : ℚ) + 1) / 2 + 1 := by linarith
  refine ⟨fun hr hs μ' hJ => ?_, fun hr hs μ' hJ => ?_, fun hne hp hq => ⟨fun μ hJ => ?_, fun μ hJ => ?_⟩⟩
  · obtain ⟨a, b, c, d, ha, hc, hb, hd, -, -, -, -, l1, l2, l3, l4, e1, -⟩ := hJ
    rw [cPair_sub _ _ _ hr hs] at e1
    obtain ⟨e2, e3⟩ := shape_lists (al ++ be) (ga ++ de) _ _ _ (by simp) (by simp)
      (pad_length _ _ _ l1) (pad_length _ _ _ l2) e1
    have k1 := len_pos ga de _ _ _ _ hd e3 fun x hx => by
      have := bound_pos ga de al be _ nga cga (lde _ le_rfl) (lbe _ le_rfl) x hx
      simp only [cPair]; push_cast; linarith
    have k2 := len_neg al be _ _ _ _ ha e2 fun x hx => by
      have := bound_neg al be ga de _ nbe cbe (lal _ le_rfl) (lga _ le_rfl) x hx
      simp only [cPair]; push_cast; linarith
    omega
  · obtain ⟨a, b, c, d, ha, hc, hb, hd, -, -, -, -, l1, l2, l3, l4, e1, -⟩ := hJ
    rw [cPair_sub _ _ _ hr hs] at e1
    obtain ⟨e2, e3⟩ := shape_lists (al ++ be) (ga ++ de) _ _ _ (by simp) (by simp)
      (pad_length _ _ _ l1) (pad_length _ _ _ l2) e1
    have k1 := len_pos al be _ _ _ _ hb e2 fun x hx => by
      have := bound_pos al be ga de _ nal cal (lbe _ le_rfl) (lde _ le_rfl) x hx
      simp only [cPair]; push_cast; linarith
    have k2 := len_neg ga de _ _ _ _ hc e3 fun x hx => by
      have := bound_neg ga de al be _ nde cde (lga _ le_rfl) (lal _ le_rfl) x hx
      simp only [cPair]; push_cast; linarith
    omega
  · obtain ⟨a, b, c, d, ha, hc, hb, hd, -, -, -, -, l1, l2, l3, l4, -, e1⟩ := hJ
    rw [cPair_sub _ _ _ hp hq] at e1
    obtain ⟨e2, e3⟩ := shape_lists (al ++ block t ++ de) (ga ++ be) _ _ _
      (by simp [hbll]; omega) (by simp) (pad_length _ _ _ l3) (pad_length _ _ _ l4) e1
    rcases hne with hne | hne
    · have k1 := len_neg ga be _ _ _ _ hc e3 fun x hx => by
        have := bound_neg ga be (al ++ block t) de _ nbe cbe (lga _ le_rfl) (up al lal _ le_rfl) x hx
        simp only [cPair, List.length_append, hbll] at this ⊢; push_cast at this ⊢; linarith
      rw [List.append_assoc] at e2
      have k2 := len_pos al (block t ++ de) _ _ _ _ hd e2 fun x hx => by
        have := bound_pos al (block t ++ de) ga be _ nal (fun e he => up_strict _ e (cal e he)
          fun h => hne (h ▸ entry_lamA al be ga de e (by simp [he]))) (dn de lde _ m1) (lbe _ m1) x hx
        simp only [cPair, List.length_append, hbll] at this ⊢; push_cast at this ⊢; linarith
      omega
    · have k2 := len_neg (al ++ block t) de _ _ _ _ ha e2 fun x hx => by
        have := bound_neg (al ++ block t) de ga be _ nde (fun e he => down_strict _ e (cde e he)
          fun h => hne (h ▸ entry_lamA al be ga de e (by simp [he]))) (up al lal _ m1) (lga _ m1) x hx
        simp only [cPair, List.length_append, hbll] at this ⊢; push_cast at this ⊢; linarith
      rw [List.append_assoc] at e3
      have k1 := len_pos ga be _ _ _ _ hb e3 fun x hx => by
        have := bound_pos ga be al (block t ++ de) _ nga cga (lbe _ le_rfl) (dn de lde _ le_rfl) x hx
        simp only [cPair, List.length_append, hbll] at this ⊢; push_cast at this ⊢; linarith
      omega
  · obtain ⟨a, b, c, d, ha, hc, hb, hd, -, -, -, -, l1, l2, l3, l4, -, e1⟩ := hJ
    rw [cPair_sub _ _ _ hp hq] at e1
    obtain ⟨e2, e3⟩ := shape_lists (al ++ de) (ga ++ block t ++ be) _ _ _
      (by simp) (by simp [hbll]; omega) (pad_length _ _ _ l3) (pad_length _ _ _ l4) e1
    rcases hne with hne | hne
    · have k1 := len_neg al de _ _ _ _ ha e2 fun x hx => by
        have := bound_neg al de (ga ++ block t) be _ nde cde (lal _ le_rfl) (up ga lga _ le_rfl) x hx
        simp only [cPair, List.length_append, hbll] at this ⊢; push_cast at this ⊢; linarith
      rw [List.append_assoc] at e3
      have k2 := len_pos ga (block t ++ be) _ _ _ _ hb e3 fun x hx => by
        have := bound_pos ga (block t ++ be) al de _ nga (fun e he => up_strict _ e (cga e he)
          fun h => hne (h ▸ entry_lamA al be ga de e (by simp [he]))) (dn be lbe _ m1) (lde _ m1) x hx
        simp only [cPair, List.length_append, hbll] at this ⊢; push_cast at this ⊢; linarith
      omega
    · have k2 := len_neg (ga ++ block t) be _ _ _ _ hc e3 fun x hx => by
        have := bound_neg (ga ++ block t) be al de _ nbe (fun e he => down_strict _ e (cbe e he)
          fun h => hne (h ▸ entry_lamA al be ga de e (by simp [he]))) (up ga lga _ m1) (lal _ m1) x hx
        simp only [cPair, List.length_append, hbll] at this ⊢; push_cast at this ⊢; linarith
      rw [List.append_assoc] at e2
      have k1 := len_pos al de _ _ _ _ hd e2 fun x hx => by
        have := bound_pos al de ga (block t ++ be) _ nal cal (lde _ le_rfl) (dn be lbe _ le_rfl) x hx
        simp only [cPair, List.length_append, hbll] at this ⊢; push_cast at this ⊢; linarith
      omega
end GlobalTheory.LowestTypeDrop
