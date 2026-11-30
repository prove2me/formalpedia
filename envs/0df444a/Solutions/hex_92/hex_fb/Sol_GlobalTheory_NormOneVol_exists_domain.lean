-- Prove2me | solution 1 for GlobalTheory.NormOneVol.exists_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:27.770048+00:00
-- url     : https://prove2.me/submissions/416da9b5-0dc1-4b90-8d18-6374048fe34f

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
namespace GlobalTheory.NormOneVol
theorem _root_.solution {Γ X : Type} [Group Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) (act : Γ → X → X) (h1 : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) (hm : ∀ g, Measurable (act g))
    (hμ : ∀ g s, MeasurableSet s → μ (act g ⁻¹' s) = μ s)
    (T : Subgroup Γ) [Finite T] (C A : Set X) (hC : MeasurableSet C) (hA : MeasurableSet A)
    (hinv : ∀ g, ∀ x ∈ A, act g x ∈ A) (hcov : ∀ x ∈ A, ∃ g, act g x ∈ C)
    (hT : ∀ x ∈ C, ∀ g, act g x ∈ C ↔ g ∈ T) (hfree : ∀ x ∈ C, ∀ g, act g x = x → g = 1) :
    ∃ F : Set X, MeasurableSet F ∧ (∀ x ∈ A, ∃ g, act g x ∈ F) ∧
      (Nat.card T : ENNReal) * μ F = μ (C ∩ A) ∧
      ∀ D : Set X, MeasurableSet D → (∀ x ∈ A, ∃ g, act g x ∈ D) → μ F ≤ μ D := by
  classical
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real X
  set F : Set X := (C ∩ A) ∩ ⋂ t : T, {x | f x ≤ f (act t x)} with hFdef
  have hF : MeasurableSet F := (hC.inter hA).inter
    (MeasurableSet.iInter fun t => measurableSet_le hf.measurable (hf.measurable.comp (hm t)))
  have huniq : ∀ x ∈ F, ∀ g, act g x ∈ F → g = 1 := by
    intro x hx g hg
    have hgT : g ∈ T := (hT x hx.1.1 g).1 hg.1.1
    have a1 : f x ≤ f (act g x) := Set.mem_iInter.1 hx.2 ⟨g, hgT⟩
    have a2 : f (act g x) ≤ f (act g⁻¹ (act g x)) := Set.mem_iInter.1 hg.2 ⟨g⁻¹, T.inv_mem hgT⟩
    rw [← hmul, inv_mul_cancel, h1] at a2
    exact hfree x hx.1.1 g (hf.injective (le_antisymm a2 a1))
  have hdisj : Pairwise (Function.onFun Disjoint fun g : Γ => act g ⁻¹' F) := by
    intro g h hgh
    refine Set.disjoint_left.2 fun x hx hx' => hgh ?_
    have : act (h * g⁻¹) (act g x) ∈ F := by
      rw [← hmul, inv_mul_cancel_right]; exact hx'
    have := huniq _ hx _ this
    exact (mul_inv_eq_one.1 this).symm
  have hcovT : ∀ x ∈ C ∩ A, ∃ t : T, act t x ∈ F := by
    intro x hx
    obtain ⟨t, ht⟩ := Finite.exists_min (fun t : T => f (act t x))
    refine ⟨t, ⟨(hT x hx.1 t).2 t.2, hinv _ _ hx.2⟩, Set.mem_iInter.2 fun s => ?_⟩
    have := ht (s * t)
    simpa [hmul] using this
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg⟩ := hcov x hx
    obtain ⟨t, ht⟩ := hcovT _ ⟨hg, hinv _ _ hx⟩
    exact ⟨t * g, by rwa [hmul]⟩
  · have e : C ∩ A = ⋃ t : T, act t ⁻¹' F := by
      ext x
      refine ⟨fun hx => Set.mem_iUnion.2 (hcovT x hx), fun hx => ?_⟩
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
      have e : x = act (t : Γ)⁻¹ (act t x) := by rw [← hmul, inv_mul_cancel, h1]
      rw [e]
      exact ⟨(hT _ ht.1.1 _).2 (T.inv_mem t.2), hinv _ _ ht.1.2⟩
    rw [e, measure_iUnion (f := fun t : T => act t ⁻¹' F) (fun s t hst => hdisj (fun h => hst (Subtype.ext h))) (fun t => hm _ hF)]
    simp only [hμ _ _ hF]
    have := Fintype.ofFinite T
    simp [tsum_fintype]
  · intro D hD hDc
    calc μ F ≤ μ (⋃ g : Γ, act g⁻¹ ⁻¹' (act g ⁻¹' F ∩ D)) := by
          refine measure_mono fun x hx => ?_
          obtain ⟨g, hg⟩ := hDc x hx.1.2
          refine Set.mem_iUnion.2 ⟨g⁻¹, ?_, by simpa using hg⟩
          show act g⁻¹ (act g⁻¹⁻¹ x) ∈ F
          rwa [← hmul, mul_inv_cancel, h1]
      _ ≤ ∑' g : Γ, μ (act g⁻¹ ⁻¹' (act g ⁻¹' F ∩ D)) := measure_iUnion_le _
      _ = ∑' g : Γ, μ (act g ⁻¹' F ∩ D) := by
          refine tsum_congr fun g => hμ _ _ ((hm _ hF).inter hD)
      _ = μ (⋃ g : Γ, act g ⁻¹' F ∩ D) := by
          refine (measure_iUnion (fun g h hgh => ?_) (fun g => (hm _ hF).inter hD)).symm
          exact (hdisj hgh).mono Set.inter_subset_left Set.inter_subset_left
      _ ≤ μ D := measure_mono (Set.iUnion_subset fun g => Set.inter_subset_right)
end GlobalTheory.NormOneVol
