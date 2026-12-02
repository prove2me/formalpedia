-- Prove2me | solution 1 for GlobalTheory.LoopV.Cov.fund_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:05:39.845037+00:00
-- url     : https://prove2.me/submissions/e09848c4-ccd9-41d4-aacc-1a2454989c6d

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_28.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizerStatement
import Definitions.hex_6e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRootStatement
import Definitions.hex_1b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBoundStatement
import Definitions.hex_86.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroupStatement
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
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
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cov
open MeasureTheory Pointwise
namespace GlobalTheory.LoopV.Cov
theorem _root_.solution {E : Type} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    (μ : Measure E) [μ.IsAddLeftInvariant] (Λ Λ' : Submodule ℤ E) [Countable Λ] (hle : Λ' ≤ Λ)
    {Q : Type} [Finite Q] (f : Λ → Q) (hf : ∀ a b : Λ, f a = f b → (a : E) - b ∈ Λ')
    (Ω : Set E) (hm : MeasurableSet Ω) (hΩ : IsAddFundamentalDomain Λ Ω μ) :
    ∃ Ω' : Set E, MeasurableSet Ω' ∧ IsAddFundamentalDomain Λ' Ω' μ ∧
      μ Ω' ≤ (Nat.card Q : ℝ≥0∞) * μ Ω := by
  classical
  let s : Setoid Λ := ⟨fun a b => (a : E) - b ∈ Λ', ⟨fun a => by simp,
    fun {a b} h => by simpa [neg_sub] using Λ'.neg_mem h,
    fun {a b c} h1 h2 => by simpa [sub_add_sub_cancel] using Λ'.add_mem h1 h2⟩⟩
  have hinj : Function.Injective (fun c : Quotient s => f c.out) := by
    intro c₁ c₂ h
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    exact Quotient.sound (hf _ _ h)
  haveI : Finite (Quotient s) := Finite.of_injective _ hinj
  letI : Fintype (Quotient s) := Fintype.ofFinite _
  letI : Fintype Q := Fintype.ofFinite _
  have hmeas : MeasurableSet (⋃ c : Quotient s, (fun x => ((c.out : Λ) : E) + x) ⁻¹' Ω) :=
    MeasurableSet.iUnion fun c => measurable_const_add _ hm
  refine ⟨_, hmeas, ⟨hmeas.nullMeasurableSet, ?_, ?_⟩, ?_⟩
  · filter_upwards [hΩ.ae_covers] with x hx
    obtain ⟨g, hg⟩ := hx
    have hc : (((⟦g⟧ : Quotient s).out : Λ) : E) - g ∈ Λ' := Quotient.mk_out (s := s) g
    refine ⟨⟨(g : E) - ((⟦g⟧ : Quotient s).out : Λ), by simpa [neg_sub] using Λ'.neg_mem hc⟩,
      Set.mem_iUnion.2 ⟨⟦g⟧, ?_⟩⟩
    change (((⟦g⟧ : Quotient s).out : Λ) : E) + (((g : E) - ((⟦g⟧ : Quotient s).out : Λ)) + x) ∈ Ω
    have hg' : (g : E) + x ∈ Ω := hg
    convert hg' using 1
    abel
  · intro g₁ g₂ hne
    have hg₁ : (g₁ : E) ∈ Λ := hle g₁.2
    have hg₂ : (g₂ : E) ∈ Λ := hle g₂.2
    let a₁ : Quotient s → Λ := fun c => ⟨(g₁ : E) - (c.out : Λ), Λ.sub_mem hg₁ (c.out : Λ).2⟩
    let a₂ : Quotient s → Λ := fun c => ⟨(g₂ : E) - (c.out : Λ), Λ.sub_mem hg₂ (c.out : Λ).2⟩
    have hsub : (g₁ +ᵥ ⋃ c : Quotient s, (fun x => ((c.out : Λ) : E) + x) ⁻¹' Ω) ∩
        (g₂ +ᵥ ⋃ c : Quotient s, (fun x => ((c.out : Λ) : E) + x) ⁻¹' Ω) ⊆
        ⋃ c₁, ⋃ c₂, (a₁ c₁ +ᵥ Ω) ∩ (a₂ c₂ +ᵥ Ω) := by
      rintro y ⟨hy1, hy2⟩
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_iUnion] at hy1 hy2
      obtain ⟨c₁, hc₁⟩ := hy1
      obtain ⟨c₂, hc₂⟩ := hy2
      refine Set.mem_iUnion.2 ⟨c₁, Set.mem_iUnion.2 ⟨c₂, ?_, ?_⟩⟩
      · rw [Set.mem_vadd_set_iff_neg_vadd_mem]
        change ((c₁.out : Λ) : E) + (-(g₁ : E) + y) ∈ Ω at hc₁
        change -((g₁ : E) - ((c₁.out : Λ) : E)) + y ∈ Ω
        convert hc₁ using 1
        abel
      · rw [Set.mem_vadd_set_iff_neg_vadd_mem]
        change ((c₂.out : Λ) : E) + (-(g₂ : E) + y) ∈ Ω at hc₂
        change -((g₂ : E) - ((c₂.out : Λ) : E)) + y ∈ Ω
        convert hc₂ using 1
        abel
    refine measure_mono_null hsub (measure_iUnion_null fun c₁ => measure_iUnion_null fun c₂ => ?_)
    refine hΩ.aedisjoint (fun heq => hne ?_)
    have he : (g₁ : E) - ((c₁.out : Λ) : E) = (g₂ : E) - ((c₂.out : Λ) : E) :=
      congrArg Subtype.val heq
    have hcc : (((c₁.out : Λ) : E) - ((c₂.out : Λ) : E)) ∈ Λ' := by
      have : ((c₁.out : Λ) : E) - ((c₂.out : Λ) : E) = (g₁ : E) - g₂ :=
        (sub_eq_sub_iff_sub_eq_sub.1 he).symm
      rw [this]
      exact Λ'.sub_mem g₁.2 g₂.2
    have hceq : c₁ = c₂ := by
      rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
      exact Quotient.sound hcc
    subst hceq
    apply Subtype.ext
    have := he
    simpa using this
  · calc μ (⋃ c : Quotient s, (fun x => ((c.out : Λ) : E) + x) ⁻¹' Ω)
        ≤ ∑ c : Quotient s, μ ((fun x => ((c.out : Λ) : E) + x) ⁻¹' Ω) :=
          measure_iUnion_fintype_le _ _
      _ = ∑ _c : Quotient s, μ Ω := by
          refine Finset.sum_congr rfl fun c _ => ?_
          exact measure_preimage_add μ _ Ω
      _ = (Fintype.card (Quotient s) : ℝ≥0∞) * μ Ω := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Nat.card Q : ℝ≥0∞) * μ Ω := by
          gcongr
          rw [Nat.card_eq_fintype_card]
          exact_mod_cast Fintype.card_le_of_injective _ hinj
end GlobalTheory.LoopV.Cov
