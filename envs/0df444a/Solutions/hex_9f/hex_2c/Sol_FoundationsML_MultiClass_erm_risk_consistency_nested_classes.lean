-- Prove2me | solution 1 for FoundationsML.MultiClass.erm_risk_consistency_nested_classes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:39:03.080239+00:00
-- url     : https://prove2.me/submissions/bdd41232-cf1f-4dd1-acb7-45ef47a04831

import Mathlib
open Filter Topology

theorem solution {F : Type*} (R : F → ℝ) (C : Set F) (Cn : ℕ → Set F)
    (hmono : Monotone Cn) (hU : ⋃ n, Cn n = C) (hne : (Cn 0).Nonempty)
    (hbdd : BddBelow (R '' C)) (a c : ℕ → ℝ)
    (hlow : ∀ n, sInf (R '' C) ≤ a n) (hup : ∀ n, a n ≤ sInf (R '' Cn n) + c n)
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 (sInf (R '' C))) := by
  set L := sInf (R '' C)
  have hsub : ∀ n, Cn n ⊆ C := fun n => hU ▸ Set.subset_iUnion Cn n
  have hneN : ∀ n, (R '' Cn n).Nonempty := fun n =>
    (hne.mono (hmono (Nat.zero_le n))).image R
  have hb : Tendsto (fun n => sInf (R '' Cn n)) atTop (𝓝 L) := by
    rw [tendsto_order]
    constructor
    · intro b hb
      exact Eventually.of_forall fun n =>
        lt_of_lt_of_le hb (csInf_le_csInf hbdd (hneN n) (Set.image_mono (hsub n)))
    · intro b hb
      have hneC : (R '' C).Nonempty := (hneN 0).mono (Set.image_mono (hsub 0))
      obtain ⟨y, ⟨f, hfC, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hneC hb
      rw [← hU, Set.mem_iUnion] at hfC
      obtain ⟨N, hN⟩ := hfC
      refine eventually_atTop.2 ⟨N, fun n hn => lt_of_le_of_lt ?_ hy⟩
      exact csInf_le (hbdd.mono (Set.image_mono (hsub n))) ⟨f, hmono hn hN, rfl⟩
  have hbc : Tendsto (fun n => sInf (R '' Cn n) + c n) atTop (𝓝 L) := by
    simpa using hb.add hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbc hlow hup
