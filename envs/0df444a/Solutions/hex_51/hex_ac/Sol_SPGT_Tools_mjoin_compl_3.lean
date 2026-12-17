-- Prove2me | solution 3 for SPGT.Tools.mjoin_compl
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-30T03:12:23.477884+00:00
-- url     : https://prove2.me/submissions/a122fc93-6482-4521-8c34-b473d2206c98

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

theorem SPGT_mjoin_compl_aux {V : Type*} (G : SimpleGraph V) (h : SPGT.IsMJoin G) :
    SPGT.IsMJoin Gᶜ := by
  obtain ⟨A, B, hA, hB, hd, h1, h2, h3, ⟨v1, a1, b1, c1A, c1B⟩, ⟨v2, a2, b2, c2A, c2B⟩,
    ⟨v3, a3, b3, c3A, c3B⟩, ⟨v4, a4, b4, c4A, c4B⟩⟩ := h
  have hne : ∀ {a b : V}, a ∈ A → b ∈ B → a ≠ b := fun ha hb hab =>
    Set.disjoint_left.mp hd ha (hab ▸ hb)
  -- complete/anticomplete swap in the complement for an outside vertex
  have cA : ∀ {v : V} {X : Set V}, v ∉ X → IsAnticompleteTo G v X → IsCompleteTo Gᶜ v X :=
    fun {v} {X} hv h x hx => (SimpleGraph.compl_adj G v x).mpr ⟨fun e => hv (e ▸ hx), h x hx⟩
  have aC : ∀ {v : V} {X : Set V}, IsCompleteTo G v X → IsAnticompleteTo Gᶜ v X :=
    fun {v} {X} h x hx hc => ((SimpleGraph.compl_adj G v x).mp hc).2 (h x hx)
  refine ⟨A, B, hA, hB, hd, ?_, ?_, ?_, ⟨v4, a4, b4, cA a4 c4A, cA b4 c4B⟩,
    ⟨v3, a3, b3, cA a3 c3A, aC c3B⟩, ⟨v2, a2, b2, aC c2A, cA b2 c2B⟩,
    ⟨v1, a1, b1, aC c1A, aC c1B⟩⟩
  · intro a ha
    obtain ⟨⟨b, hb, hab⟩, ⟨b', hb', hab'⟩⟩ := h1 a ha
    exact ⟨⟨b', hb', (SimpleGraph.compl_adj G a b').mpr ⟨hne ha hb', hab'⟩⟩,
      ⟨b, hb, fun hc => ((SimpleGraph.compl_adj G a b).mp hc).2 hab⟩⟩
  · intro b hb
    obtain ⟨⟨a, ha, hba⟩, ⟨a', ha', hba'⟩⟩ := h2 b hb
    exact ⟨⟨a', ha', (SimpleGraph.compl_adj G b a').mpr ⟨(hne ha' hb).symm, hba'⟩⟩,
      ⟨a, ha, fun hc => ((SimpleGraph.compl_adj G b a).mp hc).2 hba⟩⟩
  · intro v hvA hvB
    obtain ⟨hvA', hvB'⟩ := h3 v hvA hvB
    exact ⟨hvA'.elim (fun h => Or.inr (aC h)) (fun h => Or.inl (cA hvA h)),
      hvB'.elim (fun h => Or.inr (aC h)) (fun h => Or.inl (cA hvB h))⟩

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    SPGT.IsMJoin Gᶜ ↔ SPGT.IsMJoin G := by
  constructor
  · intro h
    simpa using SPGT_mjoin_compl_aux Gᶜ h
  · exact SPGT_mjoin_compl_aux G
