-- Prove2me | solution 1 for AirrOpenTuzaFrontier.tuza_trivial_3nu
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T09:05:50.417493+00:00
-- url     : https://prove2.me/submissions/3e74dffa-b564-49e5-a044-dac76ea23f9f

import Definitions.hex_e5.hex_3c.Def_AirrOpenTuzaFrontier
import Mathlib

open AirrOpenTuzaFrontier
theorem solution :
    ∀ (n nu : Nat) (G : SimpleGraph n),
      (∀ P : List (Triangle n), isPacking G P → P.length ≤ nu) →
      ∃ C : List (Edge n), isCover G C ∧ C.length ≤ 3 * nu := by
  intro n nu G hnu
  classical
  have hex : ∃ k, ∀ P : List (Triangle n), isPacking G P → P.length ≤ k := ⟨nu, hnu⟩
  obtain ⟨P, hP, hmax⟩ : ∃ P : List (Triangle n), isPacking G P ∧
      ∀ Q : List (Triangle n), isPacking G Q → Q.length ≤ P.length := by
    by_cases h0 : Nat.find hex = 0
    · refine ⟨[], ⟨by simp, List.Pairwise.nil⟩, fun Q hQ => ?_⟩
      have := Nat.find_spec hex Q hQ
      rw [h0] at this
      simp only [List.length_nil]
      exact this
    · have hlt := Nat.find_min hex (Nat.sub_one_lt h0)
      push_neg at hlt
      obtain ⟨P, hP, hPl⟩ := hlt
      refine ⟨P, hP, fun Q hQ => ?_⟩
      have h1 := Nat.find_spec hex Q hQ
      omega
  have aux : ∀ L : List (Triangle n), (L.flatMap triEdges).length = 3 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons t L ih => simp [List.flatMap_cons, ih, triEdges]; omega
  refine ⟨P.flatMap triEdges, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rw [List.mem_flatMap] at he
    obtain ⟨t, ht, he⟩ := he
    obtain ⟨h1, h2, h3⟩ := hP.1 t ht
    simp only [triEdges, List.mem_cons, List.mem_singleton] at he
    rcases he with rfl | rfl | rfl | he
    · exact h1
    · exact h2
    · exact h3
    · simp at he
  · intro t ht
    by_contra hno
    push_neg at hno
    have hpack : isPacking G (t :: P) := by
      refine ⟨?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact ht
        · exact hP.1 s hs
      · exact List.Pairwise.cons (fun s hs e he he' => hno e he (List.mem_flatMap.2 ⟨s, hs, he'⟩)) hP.2
    have := hmax _ hpack
    simp at this
  · rw [aux]
    have := hnu P hP
    omega
