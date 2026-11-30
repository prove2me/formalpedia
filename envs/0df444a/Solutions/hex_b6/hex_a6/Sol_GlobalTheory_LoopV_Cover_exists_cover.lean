-- Prove2me | solution 1 for GlobalTheory.LoopV.Cover.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:57:12.9076+00:00
-- url     : https://prove2.me/submissions/f41ce931-7556-42ba-8884-d76aa3a81b5e

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
import Theorems.hex_b6.hex_11.Thm_GlobalTheory_LoopV_Cover_separated
import Theorems.hex_2b.hex_09.Thm_GlobalTheory_LoopV_Cover_exists_transversal
import Theorems.hex_14.hex_10.Thm_GlobalTheory_LoopV_Cover_countable_of_discrete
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
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
namespace GlobalTheory.LoopV.Cover
theorem _root_.solution (Λ : Submodule ℤ E) [DiscreteTopology Λ] (Ω₀ : Set E)
    (h : IsAddFundamentalDomain Λ Ω₀ μ) (W : ℕ → Submodule ℝ E) (n : ℕ) (h0 : W 0 = ⊤)
    (hn : W n = ⊥) (hanti : Antitone W)
    (hrat : ∀ k, W k ≤ Submodule.span ℝ {x | x ∈ Λ ∧ x ∈ W k}) (φ : E → E → E)
    (hφ : ∀ k, ∀ x ∈ Λ, x ∈ W k → ∀ c, φ x c - c - x ∈ W (k + 1))
    (hcomp : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z ∈ Λ, ∀ c, φ x (φ y c) = φ z c) :
    ∃ Ω : Set E, MeasurableSet Ω ∧ μ Ω = μ Ω₀ ∧ ∀ c, ∃ x ∈ Λ, φ x c ∈ Ω := by
  have hF : ∀ k, ∃ F : Set E, MeasurableSet F ∧ (∀ c ∈ F, ∀ w ∈ W (k + 1), c + w ∈ F) ∧
      (∀ c, ∃ x ∈ Λ ⊓ (W k).restrictScalars ℤ, c + x ∈ F) ∧
      ∀ c ∈ F, ∀ x ∈ Λ ⊓ (W k).restrictScalars ℤ, c + x ∈ F → x ∈ W (k + 1) := fun k => by
    obtain ⟨ε, hε, hs⟩ := separated Λ (W (k + 1)) (hrat _)
    exact exists_transversal _ _ ε hε fun x hx => hs x hx.1
  choose F hFm hFW hFc hFu using hF
  have key : ∀ ψ : E → E → E, (∀ k, ∀ x ∈ Λ, x ∈ W k → ∀ c, ψ x c - c - x ∈ W (k + 1)) →
      (∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z ∈ Λ, ∀ c, ψ x (ψ y c) = ψ z c) →
      ∀ c, ∃ x ∈ Λ, ψ x c ∈ ⋂ k < n, F k := by
    intro ψ h1 h2 c
    have : ∀ m, ∃ x ∈ Λ, ∀ k < m, ψ x c ∈ F k := by
      intro m
      induction m with
      | zero => exact ⟨0, Λ.zero_mem, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      | succ m ih =>
        obtain ⟨y, hy, hyF⟩ := ih
        obtain ⟨x, hx, hxF⟩ := hFc m (ψ y c)
        obtain ⟨z, hz, hzz⟩ := h2 x hx.1 y hy
        refine ⟨z, hz, fun k hk => ?_⟩
        rw [← hzz]
        have hw := h1 m x hx.1 hx.2 (ψ y c)
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · have := hFW k _ (hyF k hk) _
            ((W (k + 1)).add_mem (hanti (by omega : k + 1 ≤ m + 1) hw) (hanti (by omega : k + 1 ≤ m) hx.2))
          convert this using 1; abel
        · have := hFW k _ hxF _ hw
          convert this using 1; abel
    obtain ⟨x, hx, hh⟩ := this n
    exact ⟨x, hx, by simpa using hh⟩
  have hm : MeasurableSet (⋂ k < n, F k) :=
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hFm k
  refine ⟨⋂ k < n, F k, hm, ?_, key φ hφ hcomp⟩
  have := countable_of_discrete Λ
  have : Countable Λ.toAddSubgroup := this
  have h' : IsAddFundamentalDomain Λ.toAddSubgroup Ω₀ μ := h
  refine IsAddFundamentalDomain.measure_eq (G := Λ.toAddSubgroup)
    (IsAddFundamentalDomain.mk' hm.nullMeasurableSet fun c => ?_) h'
  obtain ⟨x, hx, hxc⟩ := key (fun x c => x + c) (fun k x _ _ c => by simp)
    (fun x hx y hy => ⟨x + y, Λ.add_mem hx hy, fun c => by rw [add_assoc]⟩) c
  refine ⟨⟨x, hx⟩, hxc, fun y hy => Subtype.ext ?_⟩
  have hy' : (y : E) + c ∈ ⋂ k < n, F k := hy
  simp only [mem_iInter] at hy' hxc
  have : ∀ k ≤ n, (y : E) - x ∈ W k := by
    intro k hk
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      refine hFu k _ (hxc k hk) _ ⟨Λ.sub_mem y.2 hx, ih (by omega)⟩ ?_
      convert hy' k hk using 1; abel
  have := this n le_rfl
  rw [hn] at this
  exact sub_eq_zero.1 this
end GlobalTheory.LoopV.Cover
