-- Prove2me | solution 1 for Formalism.MainNotions.AlgebraicJets.exists_LL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:46.13288+00:00
-- url     : https://prove2.me/submissions/1c09c2d0-53f5-43e2-aea2-f6441db9df67

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
import Theorems.hex_ec.hex_00.Thm_Formalism_MainNotions_AlgebraicJets_exists_field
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AlgebraicJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace Formalism.MainNotions.AlgebraicJets
theorem _root_.solution (D : D7) (Tw : TwForms D) (hfin : muFin D) (h : entAlgAll D Tw) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ Set.range D.what₂.embLL ⊆ (F : Set ℂ) ∧
      (∀ u, ∀ i < D.R.m, EntIn (D.fm u) i (F : Set ℂ)) ∧ ∀ u w, ∀ i < D.R.m, EntIn (Tw.fm u (D.what₂.muAt w)) i (F : Set ℂ) := by
  classical
  haveI := D.wordFin
  obtain ⟨h1, h2⟩ := h
  unfold EntIn at h1 h2
  choose t1 ht1 he1 using h1
  choose t2 ht2 he2 using h2
  haveI := hfin.to_subtype
  have hrep : ∀ μ : Set.range D.what₂.muAt, ∃ w, D.what₂.muAt w = μ.1 := fun μ => μ.2
  choose wr hwr using hrep
  let S : Set ℂ := (⋃ (u : D.what₂.Word) (i : Fin D.R.m) (a) (b), {t1 u i i.2 a b}) ∪
    ⋃ (u : D.what₂.Word) (μ : Set.range D.what₂.muAt) (i : Fin D.R.m) (a) (b), {t2 u (wr μ) i i.2 a b}
  have hSfin : S.Finite :=
    (Set.finite_iUnion fun u => Set.finite_iUnion fun i => Set.finite_iUnion fun a =>
      Set.finite_iUnion fun b => Set.finite_singleton _).union
    (Set.finite_iUnion fun u => Set.finite_iUnion fun μ => Set.finite_iUnion fun i =>
      Set.finite_iUnion fun a => Set.finite_iUnion fun b => Set.finite_singleton _)
  have hSA : S ⊆ (Qbar : Set ℂ) := by
    intro z hz
    simp only [S, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    rcases hz with ⟨u, i, a, b, rfl⟩ | ⟨u, μ, i, a, b, rfl⟩
    · exact ht1 u i i.2 a b
    · exact ht2 u (wr μ) i i.2 a b
  obtain ⟨F, hF, hLL, hSF⟩ := exists_field D S hSfin hSA
  refine ⟨F, hF, hLL, ?_, ?_⟩
  · intro u i hi a
    refine ⟨t1 u i hi a, fun b => hSF ?_, he1 u i hi a⟩
    simp only [S, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
    exact Or.inl ⟨u, ⟨i, hi⟩, a, b, rfl⟩
  · intro u w i hi
    let μ : Set.range D.what₂.muAt := ⟨D.what₂.muAt w, w, rfl⟩
    have e : D.what₂.muAt (wr μ) = D.what₂.muAt w := hwr μ
    rw [← e]
    intro a
    refine ⟨t2 u (wr μ) i hi a, fun b => hSF ?_, he2 u (wr μ) i hi a⟩
    simp only [S, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
    exact Or.inr ⟨u, μ, ⟨i, hi⟩, a, b, rfl⟩
end Formalism.MainNotions.AlgebraicJets
