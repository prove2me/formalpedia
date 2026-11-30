-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.greedy_block_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:18:54.100955+00:00
-- url     : https://prove2.me/submissions/432beafc-1c78-4e47-a8ff-cbd82f6fa307

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (n M : ℕ) (hn : 0 < n) (Hs : List Network)
    (hsmall : ∀ H ∈ Hs, normalizedSize n M H ≤ n) :
    ∃ blocks : List (List Network),
      blocks.flatten = Hs ∧
      (∀ B ∈ blocks, (B.map (normalizedSize n M)).sum ≤ 2 * n) ∧
      (blocks.length : ℝ) ≤ 1 + (Hs.map (normalizedSize n M)).sum / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn : ∀ H : Network, 0 ≤ normalizedSize n M H := by
    intro H; unfold normalizedSize; positivity
  have hsumnn : ∀ B : List Network, 0 ≤ (B.map (normalizedSize n M)).sum := by
    intro B; induction B with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons]; linarith [hnn a]
  have tailsum : ∀ bs : List (List Network), (∀ B ∈ bs, (n : ℝ) ≤ (B.map (normalizedSize n M)).sum) →
      (bs.length : ℝ) * n ≤ (bs.flatten.map (normalizedSize n M)).sum := by
    intro bs
    induction bs with
    | nil => intro _; simp
    | cons b l ih =>
      intro h
      have h1 := h b (by simp)
      have h2 := ih (fun B hB => h B (by simp [hB]))
      simp only [List.length_cons, List.flatten_cons, List.map_append, List.sum_append]
      push_cast; linarith
  -- strengthened claim: every block except possibly the first has size ≥ n
  have key : ∀ L : List Network, (∀ H ∈ L, normalizedSize n M H ≤ n) →
      ∃ blocks : List (List Network), blocks.flatten = L ∧
        (∀ B ∈ blocks, (B.map (normalizedSize n M)).sum ≤ 2 * n) ∧
        (∀ B ∈ blocks.tail, (n : ℝ) ≤ (B.map (normalizedSize n M)).sum) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], rfl, by simp, by simp⟩
    | cons x rest ih =>
      intro hL
      have hx : normalizedSize n M x ≤ n := hL x (by simp)
      obtain ⟨bl, hfl, hle, htl⟩ := ih (fun H hH => hL H (by simp [hH]))
      cases bl with
      | nil =>
        refine ⟨[[x]], by simp [← hfl], ?_, by simp⟩
        intro B hB; simp at hB; subst hB; simp; linarith
      | cons b0 bs =>
        by_cases hb : (b0.map (normalizedSize n M)).sum < n
        · refine ⟨(x :: b0) :: bs, by simp [← hfl], ?_, ?_⟩
          · intro B hB
            simp only [List.mem_cons] at hB
            rcases hB with hB | hB
            · subst hB; simp only [List.map_cons, List.sum_cons]; linarith
            · exact hle B (by simp [hB])
          · intro B hB; exact htl B (by simpa using hB)
        · push_neg at hb
          refine ⟨[x] :: b0 :: bs, by simp [← hfl], ?_, ?_⟩
          · intro B hB
            simp only [List.mem_cons] at hB
            rcases hB with hB | hB
            · subst hB; simp; linarith
            · exact hle B (by simpa using hB)
          · intro B hB
            simp only [List.tail_cons, List.mem_cons] at hB
            rcases hB with hB | hB
            · subst hB; exact hb
            · exact htl B (by simpa using hB)
  obtain ⟨bl, hfl, hle, htl⟩ := key Hs hsmall
  refine ⟨bl, hfl, hle, ?_⟩
  have hcnt : ((bl.length : ℝ) - 1) * n ≤ (Hs.map (normalizedSize n M)).sum := by
    rw [← hfl]
    cases bl with
    | nil => simp
    | cons b0 bs =>
      have := tailsum bs (fun B hB => htl B (by simpa using hB))
      have h0 := hsumnn b0
      simp only [List.length_cons, List.flatten_cons, List.map_append, List.sum_append]
      push_cast; linarith
  have : ((bl.length : ℝ) - 1) ≤ (Hs.map (normalizedSize n M)).sum / n := by
    rw [le_div_iff₀ hnr]; exact hcnt
  linarith
