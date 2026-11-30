-- Prove2me | solution 1 for SPGT.S13.appearsIn_K4_imp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:40:25.428147+00:00
-- url     : https://prove2.me/submissions/0d8a0feb-da9c-4655-97fd-36afb43ed238

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn

open StrongPerfectGraph.OddPrism

theorem S13A_infix_idx {α : Type*} {x y : α} {L : List α} (h : [x, y] <:+: L) :
    ∃ k, k + 1 < L.length ∧ L[k]? = some x ∧ L[k + 1]? = some y := by
  obtain ⟨s, u, rfl⟩ := h
  refine ⟨s.length, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [List.append_assoc, List.getElem?_append_right (by omega)]
    simp

theorem S13A_len2 {α : Type*} {L : List α} {a b : α} (hab : a ≠ b)
    (h1 : L.head? = some a) (h2 : L.getLast? = some b) : 2 ≤ L.length := by
  match L, h1, h2 with
  | [], h1, _ => simp at h1
  | [z], h1, h2 => simp at h1 h2; exact absurd (h1.symm.trans h2) hab
  | _ :: _ :: _, _, _ => simp

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : StrongPerfectGraph.OddPrism.AppearsIn StrongPerfectGraph.OddPrism.K4 G) :
    SPGT.AppearsK4 G := by
  obtain ⟨n, H, ⟨φ, t, hrev, htr, hint, hdisj, hcov, hedge⟩, hbip, hemb⟩ := h
  have adj : ∀ u v : Fin 4, u ≠ v → K4.Adj u v := fun u v huv => huv
  refine ⟨n, H, φ, t, ⟨φ.injective, ?_, ?_, ?_, ?_, ?_⟩, hbip, hemb⟩
  · intro i j hij
    obtain ⟨h1, h2, h3, -⟩ := htr i j (adj _ _ hij.ne)
    exact ⟨S13A_len2 (fun e => hij.ne (φ.injective e)) h1 h2, h3, h1, h2⟩
  · intro w
    rcases hcov w with ⟨k, rfl⟩ | ⟨u, v, huv, hw⟩
    · obtain ⟨k', hk'⟩ : ∃ k' : Fin 4, k' ≠ k := ⟨k + 1, by revert k; decide⟩
      rcases lt_or_gt_of_ne hk' with hlt | hlt
      · refine ⟨k', k, hlt, ?_⟩
        exact List.mem_of_getLast? (htr k' k (adj _ _ hlt.ne)).2.1
      · refine ⟨k, k', hlt, ?_⟩
        exact List.mem_of_mem_head? (htr k k' (adj _ _ hlt.ne)).1
    · rcases lt_or_gt_of_ne (show u ≠ v from huv) with hlt | hlt
      · exact ⟨u, v, hlt, hw⟩
      · refine ⟨v, u, hlt, ?_⟩
        rw [hrev u v huv]
        exact List.mem_reverse.mpr hw
  · intro i j hij k hk
    by_contra hne
    push Not at hne
    exact hint i j (adj _ _ hij.ne) (φ k) hk (fun e => hne.1 (φ.injective e))
      (fun e => hne.2 (φ.injective e)) ⟨k, rfl⟩
  · intro i j k l hij hkl hne w hw1 hw2
    have hs : s(i, j) ≠ s(k, l) := by
      intro e
      rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact absurd (hij.trans hkl) (lt_irrefl _)
    obtain ⟨m, hm⟩ := hdisj i j k l (adj _ _ hij.ne) (adj _ _ hkl.ne) hs w hw1 hw2
    exact ⟨m, hm.symm⟩
  · intro x y
    constructor
    · intro hxy
      obtain ⟨u, v, huv, hin⟩ := hedge x y hxy
      rcases lt_or_gt_of_ne (show u ≠ v from huv) with hlt | hlt
      · obtain ⟨k, hk, h1, h2⟩ := S13A_infix_idx hin
        exact ⟨u, v, hlt, k, hk, Or.inl ⟨h1, h2⟩⟩
      · have hin' : [y, x] <:+: t v u := by
          rw [hrev u v huv]
          have := List.reverse_infix.mpr hin
          simpa using this
        obtain ⟨k, hk, h1, h2⟩ := S13A_infix_idx hin'
        exact ⟨v, u, hlt, k, hk, Or.inr ⟨h1, h2⟩⟩
    · rintro ⟨i, j, hij, k, hk, hc⟩
      have hch := (htr i j (adj _ _ hij.ne)).2.2.2
      have hk0 : k < (t i j).length := by omega
      have hA := hch.getElem k hk
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [List.getElem?_eq_getElem hk0] at h1
        rw [List.getElem?_eq_getElem hk] at h2
        simp only [Option.some.injEq] at h1 h2
        rw [← h1, ← h2]; exact hA
      · rw [List.getElem?_eq_getElem hk0] at h1
        rw [List.getElem?_eq_getElem hk] at h2
        simp only [Option.some.injEq] at h1 h2
        rw [← h1, ← h2]; exact hA.symm
