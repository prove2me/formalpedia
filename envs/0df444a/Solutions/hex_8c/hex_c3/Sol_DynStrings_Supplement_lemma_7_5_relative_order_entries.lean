-- Prove2me | solution 1 for DynStrings.Supplement.lemma_7_5_relative_order_entries
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T20:39:42.924557+00:00
-- url     : https://prove2.me/submissions/c1ab7613-1f4d-41f4-bb83-e5c903cdfba6

import Definitions.hex_d9.hex_68.Def_DynStrings_Supplement_NeededPairs
import Theorems.hex_37.hex_18.Thm_DynStrings_lemma_5_4_active_pairs

open DynStrings DynStrings.Supplement

theorem solution :
    ∃ B : ℝ, 0 < B ∧ ∀ (α : Type) [DecidableEq α]
      (lt : ℕ → StrSym α → StrSym α → Prop), IsOrderFamily lt →
      ∀ (X : List α) (C : Multiset (List α)), X ≠ [] →
        let R := neededPairs lt (X ::ₘ C) \ neededPairs lt C
        R.Finite ∧ (R.ncard : ℝ) ≤ B * Lam X C := by
  obtain ⟨B, hB, h⟩ := lemma_5_4_active_pairs
  refine ⟨B, hB, ?_⟩
  intro α _ lt hlt X C hX R
  obtain ⟨hfinite, hbound⟩ := h α X C lt hX hlt
  let f : StrSym α × ℕ → StrSym α × ℕ := fun p => (p.1, p.2 - 1)
  have hf (p : StrSym α × ℕ) (hp : p ∈ R) : f p ∈ activePairs lt X C := by
    obtain ⟨⟨he, hk, ha, Y, hY, hlen, hm⟩, hn⟩ := hp
    rw [Multiset.mem_cons] at hY
    have hY' : Y = X := hY.resolve_right (fun hY => hn ⟨he, hk, ha, Y, hY, hlen, hm⟩)
    subst Y
    have hs : p.2 - 1 + 1 = p.2 := by omega
    refine ⟨hlen, hm, ?_, ?_⟩
    · change Active (p.2 - 1 + 1) p.1
      rwa [hs]
    · intro Z hZ hZlen hz
      exact hn ⟨he, hk, ha, Z, hZ, hZlen, hz⟩
  have hinj : Set.InjOn f R := by
    intro p hp q hq heq
    have hp' : 2 ≤ p.2 := hp.1.2.1
    have hq' : 2 ≤ q.2 := hq.1.2.1
    have hsym : (f p).1 = (f q).1 := congrArg Prod.fst heq
    apply Prod.ext (show p.1 = q.1 from hsym)
    have hn : p.2 - 1 = q.2 - 1 := congrArg Prod.snd heq
    omega
  have hle : (R.ncard : ℝ) ≤ ((activePairs lt X C).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard_of_injOn f hf hinj hfinite
  exact ⟨hfinite.of_injOn hf hinj, hle.trans hbound⟩
