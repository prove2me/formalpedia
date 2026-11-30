-- Prove2me | solution 1 for SPGT.S58.lemma_8_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:56:31.284132+00:00
-- url     : https://prove2.me/submissions/77c3a7f4-bc28-46c5-9975-c7d6e3db0863

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

import Theorems.hex_78.hex_dd.Thm_SPGT_S58_saturates_of_all_choices
import Theorems.hex_ac.hex_5c.Thm_SPGT_S58_choice_flip_e
import Theorems.hex_da.hex_97.Thm_SPGT_S58_lemma_8_4_step
import Theorems.hex_66.hex_47.Thm_SPGT_S58_lemma_8_4_K4

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (hnd : IsK4Graph J → IsNondegenerateSS J G S N) (y : V) (hy : y ∉ ssVerts J S)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R)
    (hsat : Saturates J (appS R) (appN J R) {x | G.Adj y x}) :
    Saturates J S N {x | G.Adj y x} ∨ EnlargementAppearsNondeg J G ∨
      (IsK4Graph J ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') := by
  by_cases hall : ∀ R', IsChoiceOfRungs J G S N R' → Saturates J (appS R') (appN J R') {x | G.Adj y x}
  · exact Or.inl (saturates_of_all_choices G J S N hS _ hall)
  · push Not at hall
    obtain ⟨R0, hR0, hns⟩ := hall
    have hE : ∃ a b, J.Adj a b := by
      obtain ⟨h4, hc⟩ := hJ
      have h := hc ∅ (by simp)
      have e : ((↑(∅ : Finset W) : Set W)ᶜ) = Set.univ := by simp
      rw [e] at h
      have hconn := (SimpleGraph.induceUnivIso J).connected_iff.mp h
      obtain ⟨a, b, hab⟩ : ∃ a b : W, a ≠ b :=
        Fintype.exists_pair_of_one_lt_card (by omega)
      obtain ⟨p⟩ := hconn.preconnected a b
      cases p with
      | nil => exact absurd rfl hab
      | cons h _ => exact ⟨_, _, h⟩
    obtain ⟨R₁, R₂, h1, h2, hs1, hs2, hdiff⟩ := choice_flip_e G J S N
      (fun R' => Saturates J (appS R') (appN J R') {x | G.Adj y x}) R R0 hR hR0 hE hsat hns
    rcases lemma_8_4_step G hG J hJ S N hS hnd y hy R₁ R₂ h1 h2 hs1 hs2 hdiff with hk | h | h
    · rcases lemma_8_4_K4 G hG J hJ S N hS hnd y hy R₁ R₂ h1 h2 hs1 hs2 hdiff hk with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
