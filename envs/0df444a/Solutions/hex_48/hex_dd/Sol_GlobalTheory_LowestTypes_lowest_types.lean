-- Prove2me | solution 1 for GlobalTheory.LowestTypes.lowest_types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:35.35203+00:00
-- url     : https://prove2.me/submissions/92d13198-3906-4801-85dd-9ec9d8ed2bae

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Theorems.hex_bc.hex_87.Thm_GlobalTheory_LowestTypes_below_append
import Theorems.hex_a8.hex_9d.Thm_GlobalTheory_LowestTypes_below_nonneg
import Theorems.hex_6a.hex_38.Thm_GlobalTheory_LowestTypes_below_le
import Theorems.hex_e4.hex_36.Thm_GlobalTheory_LowestTypes_below_all
import Theorems.hex_94.hex_7a.Thm_GlobalTheory_LowestTypes_below_none
import Theorems.hex_9c.hex_82.Thm_GlobalTheory_LowestTypes_shiftNu_blattner
import Theorems.hex_77.hex_27.Thm_GlobalTheory_LowestTypes_forall_ofBlocks
import Theorems.hex_82.hex_eb.Thm_GlobalTheory_LowestTypes_isParam_ofBlocks
import Theorems.hex_e7.hex_66.Thm_GlobalTheory_LowestTypes_jointShape_of_lists
import Theorems.hex_96.hex_89.Thm_GlobalTheory_LowestTypes_pairwise_map_count
import Theorems.hex_c7.hex_74.Thm_GlobalTheory_LowestTypes_int_count
import Theorems.hex_36.hex_46.Thm_GlobalTheory_LowestTypes_length_block
import Theorems.hex_15.hex_38.Thm_GlobalTheory_LowestTypes_mem_block
import Theorems.hex_e0.hex_00.Thm_GlobalTheory_LowestTypes_block_pairwise
import Theorems.hex_8a.hex_9a.Thm_GlobalTheory_LowestTypes_below_block
import Theorems.hex_fd.hex_12.Thm_GlobalTheory_LowestTypes_below_le_top
import Theorems.hex_51.hex_55.Thm_GlobalTheory_LowestTypes_le_below_bot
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
open GlobalTheory GlobalTheory.LowestTypes
namespace GlobalTheory.LowestTypes
theorem _root_.solution : ∀ (t : ℕ) (al be ga de : List ℚ), HypA t al be ga de → JointShape _ _ _ _ (blattner (lamA al be ga de)) (blattner (lamA' t al be ga de)) ∧ IsParam (lamA al be ga de) ∧ IsParam (lamA' t al be ga de) ∧ (∀ a, (0 < lamA al be ga de a → 0 ≤ shiftNu (cPair (al.length + de.length + t) (ga.length + be.length)) (blattner (lamA al be ga de)) a) ∧ (lamA al be ga de a < 0 → shiftNu (cPair (al.length + de.length + t) (ga.length + be.length)) (blattner (lamA al be ga de)) a ≤ 0)) ∧ (∀ c, ((t : ℚ) / 2 < lamA' t al be ga de c → 0 ≤ shiftNu (cPair (al.length + be.length) (ga.length + de.length)) (blattner (lamA' t al be ga de)) c) ∧ (lamA' t al be ga de c ≤ (t : ℚ) / 2 → shiftNu (cPair (al.length + be.length) (ga.length + de.length)) (blattner (lamA' t al be ga de)) c ≤ 0)) := by
  intro t al be ga de h
  obtain ⟨-, -, sa, sb, sc, sd, nd, hpos, hneg, hco, habs⟩ := h
  have t0 : (0 : ℚ) ≤ t := Nat.cast_nonneg t
  have ha : ∀ e ∈ al, ((t : ℚ) + 1) / 2 ≤ e ∧ ∃ k : ℤ, e = ((t : ℚ) + 1) / 2 + k := fun e he => by
    have := habs e (by simp [he])
    rw [abs_of_pos (hpos e (by simp [he]))] at this
    exact ⟨this, hco e (by simp [he])⟩
  have hc : ∀ e ∈ ga, ((t : ℚ) + 1) / 2 ≤ e ∧ ∃ k : ℤ, e = ((t : ℚ) + 1) / 2 + k := fun e he => by
    have := habs e (by simp [he])
    rw [abs_of_pos (hpos e (by simp [he]))] at this
    exact ⟨this, hco e (by simp [he])⟩
  have hb : ∀ e ∈ be, e ≤ -(((t : ℚ) + 1) / 2) ∧ ∃ k : ℤ, e = ((t : ℚ) + 1) / 2 + k :=
    fun e he => by
      have := habs e (by simp [he])
      rw [abs_of_neg (hneg e (by simp [he]))] at this
      exact ⟨by linarith, hco e (by simp [he])⟩
  have hd : ∀ e ∈ de, e ≤ -(((t : ℚ) + 1) / 2) ∧ ∃ k : ℤ, e = ((t : ℚ) + 1) / 2 + k :=
    fun e he => by
      have := habs e (by simp [he])
      rw [abs_of_neg (hneg e (by simp [he]))] at this
      exact ⟨by linarith, hco e (by simp [he])⟩
  have hk := @mem_block t
  have nac : ∀ u ∈ al, ∀ v ∈ ga, u ≠ v := fun u hu v hv =>
    (List.nodup_append.1 (List.nodup_append.1 nd).1).2.2 u (by simp [hu]) v hv
  have nbd : ∀ u ∈ be, ∀ v ∈ de, u ≠ v := fun u hu v hv =>
    (List.nodup_append.1 nd).2.2 u (by simp [hu]) v hv
  have s1 : (al ++ be).Pairwise (· > ·) := List.pairwise_append.2 ⟨sa, sb, fun u hu v hv => by
    show v < u; linarith [(ha u hu).1, (hb v hv).1]⟩
  have s2 : (ga ++ de).Pairwise (· > ·) := List.pairwise_append.2 ⟨sc, sd, fun u hu v hv => by
    show v < u; linarith [(hc u hu).1, (hd v hv).1]⟩
  have s3 : (al ++ block t ++ de).Pairwise (· > ·) :=
    List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨sa, block_pairwise t, fun u hu v hv => by
      show v < u; linarith [(ha u hu).1, (hk hv).2.1]⟩, sd, fun u hu v hv => by
      show v < u
      rcases List.mem_append.1 hu with hu | hu
      · linarith [(ha u hu).1, (hd v hv).1]
      · linarith [(hk hu).1, (hd v hv).1]⟩
  have s4 : (ga ++ be).Pairwise (· > ·) := List.pairwise_append.2 ⟨sc, sb, fun u hu v hv => by
    show v < u; linarith [(hc u hu).1, (hb v hv).1]⟩
  have nd1 : ((al ++ be) ++ (ga ++ de)).Nodup := by rwa [← List.append_assoc]
  have nd2 : ((al ++ block t ++ de) ++ (ga ++ be)).Nodup := by
    refine List.nodup_append.2 ⟨s3.imp fun h => h.ne', s4.imp fun h => h.ne', ?_⟩
    intro u hu v hv e
    subst e
    simp only [List.mem_append] at hu hv
    rcases hu with (hu | hu) | hu <;> rcases hv with hv | hv
    · exact nac u hu u hv rfl
    · linarith [(ha u hu).1, (hb u hv).1]
    · linarith [(hk hu).2.1, (hc u hv).1]
    · linarith [(hk hu).1, (hb u hv).1]
    · linarith [(hd u hu).1, (hc u hv).1]
    · exact nbd u hv u hu rfl
  have l1 : (al ++ be).length = al.length + be.length := by simp
  have l2 : (ga ++ de).length = ga.length + de.length := by simp
  have l3 : (al ++ block t ++ de).length = al.length + de.length + t := by
    simp [length_block]; omega
  have l4 : (ga ++ be).length = ga.length + be.length := by simp

  have top : ∀ {v : ℚ}, ((t : ℚ) + 1) / 2 ≤ v → below be v = be.length ∧ below de v = de.length ∧
      below (block t) v = t := fun hv =>
    ⟨below_all fun e he => by linarith [(hb e he).1],
      below_all fun e he => by linarith [(hd e he).1],
      by rw [below_all fun e he => by linarith [(hk he).2.1], length_block]⟩
  have bot : ∀ {v : ℚ}, v ≤ -(((t : ℚ) + 1) / 2) → below al v = 0 ∧ below ga v = 0 ∧
      below (block t) v = 0 := fun hv =>
    ⟨below_none fun e he => by linarith [(ha e he).1],
      below_none fun e he => by linarith [(hc e he).1],
      below_none fun e he => by linarith [(hk he).1]⟩
  have mid : ∀ {v : ℚ}, v ∈ block t → below al v = 0 ∧ below ga v = 0 ∧
      below be v = be.length ∧ below de v = de.length := fun hv =>
    ⟨below_none fun e he => by linarith [(ha e he).1, (hk hv).2.1],
      below_none fun e he => by linarith [(hc e he).1, (hk hv).2.1],
      below_all fun e he => by linarith [(hb e he).1, (hk hv).1],
      below_all fun e he => by linarith [(hd e he).1, (hk hv).1]⟩

  set fa : ℚ → ℚ := fun v => v + below ga v - below al v + -(((t : ℚ) + 1) / 2) with hfa
  set fc : ℚ → ℚ := fun v => v + below al v - below ga v + (((t : ℚ) - 1) / 2) with hfc
  set fb : ℚ → ℚ := fun v => v + below de v - below be v +
    ((be.length : ℚ) - de.length - ((t : ℚ) + 1) / 2) with hfb
  set fd : ℚ → ℚ := fun v => v + below be v - below de v +
    ((de.length : ℚ) - be.length + ((t : ℚ) - 1) / 2) with hfd
  have pa : ∀ v ∈ al, 0 ≤ fa v := fun v hv => by
    have := below_le_top sa ha hv
    have := below_nonneg ga v
    simp only [hfa]; linarith
  have pc : ∀ v ∈ ga, 0 ≤ fc v := fun v hv => by
    have := below_le_top sc hc hv
    have := below_nonneg al v
    simp only [hfc]; linarith
  have pb : ∀ v ∈ be, fb v ≤ 0 := fun v hv => by
    have := le_below_bot sb hb hv
    have := below_le de v
    simp only [hfb]; linarith
  have pd : ∀ v ∈ de, fd v ≤ 0 := fun v hv => by
    have := le_below_bot sd hd hv
    have := below_le be v
    simp only [hfd]; linarith
  have E1 := shiftNu_blattner l1 l2 nd1
    (cPair (al.length + de.length + t) (ga.length + be.length))
  have E2 := shiftNu_blattner l3 l4 nd2 (cPair (al.length + be.length) (ga.length + de.length))
  set F1 : ℚ → ℚ := fun v => v + below (ga ++ de) v - below (al ++ be) v - 1 / 2 +
    (((al.length + be.length : ℕ) : ℚ) - (ga.length + de.length : ℕ)) / 2 -
    cPair (al.length + de.length + t) (ga.length + be.length) with hF1
  set F2 : ℚ → ℚ := fun v => v + below (al ++ be) v - below (ga ++ de) v - 1 / 2 +
    (((ga.length + de.length : ℕ) : ℚ) - (al.length + be.length : ℕ)) / 2 +
    cPair (al.length + de.length + t) (ga.length + be.length) with hF2
  set F3 : ℚ → ℚ := fun v => v + below (ga ++ be) v - below (al ++ block t ++ de) v - 1 / 2 +
    (((al.length + de.length + t : ℕ) : ℚ) - (ga.length + be.length : ℕ)) / 2 -
    cPair (al.length + be.length) (ga.length + de.length) with hF3
  set F4 : ℚ → ℚ := fun v => v + below (al ++ block t ++ de) v - below (ga ++ be) v - 1 / 2 +
    (((ga.length + be.length : ℕ) : ℚ) - (al.length + de.length + t : ℕ)) / 2 +
    cPair (al.length + be.length) (ga.length + de.length) with hF4
  have c1a : ∀ v ∈ al, F1 v = fa v := fun v hv => by
    obtain ⟨x1, x2, x3⟩ := top (ha v hv).1
    simp only [hF1, hfa, below_append, cPair, x1, x2]; push_cast; ring
  have c1b : ∀ v ∈ be, F1 v = fb v := fun v hv => by
    obtain ⟨x1, x2, x3⟩ := bot (hb v hv).1
    simp only [hF1, hfb, below_append, cPair, x1, x2]; push_cast; ring
  have c2c : ∀ v ∈ ga, F2 v = fc v := fun v hv => by
    obtain ⟨x1, x2, x3⟩ := top (hc v hv).1
    simp only [hF2, hfc, below_append, cPair, x1, x2]; push_cast; ring
  have c2d : ∀ v ∈ de, F2 v = fd v := fun v hv => by
    obtain ⟨x1, x2, x3⟩ := bot (hd v hv).1
    simp only [hF2, hfd, below_append, cPair, x1, x2]; push_cast; ring
  have c3a : ∀ v ∈ al, F3 v = fa v := fun v hv => by
    obtain ⟨x1, x2, x3⟩ := top (ha v hv).1
    simp only [hF3, hfa, below_append, cPair, x1, x2, x3]; push_cast; ring
  have c3k : ∀ v ∈ block t, F3 v = 0 := fun v hv => by
    obtain ⟨x1, x2, x3, x4⟩ := mid hv
    simp only [hF3, below_append, cPair, x1, x2, x3, x4, below_block hv]; push_cast; ring
  have c3d : ∀ v ∈ de, F3 v = fd v := fun v hv => by
    obtain ⟨x1, x2, x3⟩ := bot (hd v hv).1
    simp only [hF3, hfd, below_append, cPair, x1, x2, x3]; push_cast; ring
  have c4c : ∀ v ∈ ga, F4 v = fc v := fun v hv => by
    obtain ⟨x1, x2, x3⟩ := top (hc v hv).1
    simp only [hF4, hfc, below_append, cPair, x1, x2, x3]; push_cast; ring
  have c4b : ∀ v ∈ be, F4 v = fb v := fun v hv => by
    obtain ⟨x1, x2, x3⟩ := bot (hb v hv).1
    simp only [hF4, hfb, below_append, cPair, x1, x2, x3]; push_cast; ring
  refine ⟨?_, isParam_ofBlocks l1 l2 s1 s2 nd1 t fun e he => hco e (by rwa [List.append_assoc]),
    isParam_ofBlocks l3 l4 s3 s4 nd2 t fun e he => ?_, fun a => ?_, fun a => ?_⟩
  · refine jointShape_of_lists (t := t) (la := al.map fa) (lb := be.map fb) (lc := ga.map fc)
      (ld := de.map fd) (pairwise_map_count sa (fun e he => (ha e he).2) _)
      (pairwise_map_count sb (fun e he => (hb e he).2) _)
      (pairwise_map_count sc (fun e he => (hc e he).2) _)
      (pairwise_map_count sd (fun e he => (hd e he).2) _)
      (List.forall_mem_map.2 fun v hv => ⟨pa v hv, int_count _ _ (ha v hv).2 ⟨0, by simp⟩⟩)
      (List.forall_mem_map.2 fun v hv => ⟨pb v hv, int_count _ _ (hb v hv).2
        ⟨be.length - de.length, by push_cast; ring⟩⟩)
      (List.forall_mem_map.2 fun v hv => ⟨pc v hv, int_count _ _ (hc v hv).2
        ⟨t, by push_cast; ring⟩⟩)
      (List.forall_mem_map.2 fun v hv => ⟨pd v hv, int_count _ _ (hd v hv).2
        ⟨de.length - be.length + t, by push_cast; ring⟩⟩)
      (by simp) (by simp) (by simp) (by simp) ?_ ?_
    · rw [lamA, E1, List.map_append, List.map_append, List.map_congr_left c1a,
        List.map_congr_left c1b, List.map_congr_left c2c, List.map_congr_left c2d]
    · rw [lamA', E2, List.map_append, List.map_append, List.map_append, List.map_congr_left c3a,
        List.map_congr_left c3k, List.map_congr_left c3d, List.map_congr_left c4c,
        List.map_congr_left c4b, List.map_const', length_block]
  · simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he | he
    exacts [(ha e he).2, (hk he).2.2, (hd e he).2, (hc e he).2, (hb e he).2]
  · rw [lamA, E1]
    refine forall_ofBlocks l1 l2 F1 F2 (fun v w => (0 < v → 0 ≤ w) ∧ (v < 0 → w ≤ 0))
      (fun v hv => ?_) (fun v hv => ?_) a <;> rcases List.mem_append.1 hv with hv | hv
    · exact ⟨fun _ => c1a v hv ▸ pa v hv, fun h => by linarith [(ha v hv).1]⟩
    · exact ⟨fun h => by linarith [(hb v hv).1], fun _ => c1b v hv ▸ pb v hv⟩
    · exact ⟨fun _ => c2c v hv ▸ pc v hv, fun h => by linarith [(hc v hv).1]⟩
    · exact ⟨fun h => by linarith [(hd v hv).1], fun _ => c2d v hv ▸ pd v hv⟩
  · rw [lamA', E2]
    refine forall_ofBlocks l3 l4 F3 F4
      (fun v w => ((t : ℚ) / 2 < v → 0 ≤ w) ∧ (v ≤ (t : ℚ) / 2 → w ≤ 0))
      (fun v hv => ?_) (fun v hv => ?_) a <;> rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_append.1 hv with hv | hv
      · exact ⟨fun _ => c3a v hv ▸ pa v hv, fun h => by linarith [(ha v hv).1]⟩
      · exact ⟨fun _ => (c3k v hv).ge, fun _ => (c3k v hv).le⟩
    · exact ⟨fun h => by linarith [(hd v hv).1], fun _ => c3d v hv ▸ pd v hv⟩
    · exact ⟨fun _ => c4c v hv ▸ pc v hv, fun h => by linarith [(hc v hv).1]⟩
    · exact ⟨fun h => by linarith [(hb v hv).1], fun _ => c4b v hv ▸ pb v hv⟩
end GlobalTheory.LowestTypes
