-- Prove2me | solution 1 for SPGT.S13.no_nine_vertex_even_prism
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:14.956645+00:00
-- url     : https://prove2.me/submissions/527e98a5-28d5-41c6-8c12-15318d0a3c4d

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core

open SPGT StrongPerfectGraph.Main

theorem S13A_three {V : Type*} {G : SimpleGraph V} {x y z : V}
    (h : IsInducedPath G [x, y, z]) :
    x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z := by
  have hn := h.2.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hn
  have h01 := (h.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩).mpr (by simp)
  have h12 := (h.2.2 ⟨1, by simp⟩ ⟨2, by simp⟩).mpr (by simp)
  have h02 := h.2.2 ⟨0, by simp⟩ ⟨2, by simp⟩
  simp at h01 h12 h02
  exact ⟨hn.1.1, hn.2.1, hn.1.2, h01, h12, h02⟩

theorem S13A_len_le {α : Type*} {L M : List α} (hL : L.Nodup) (hs : L ⊆ M) :
    L.length ≤ M.length :=
  (hL.subperm hs).length_le

theorem S13A_hd_ne_last {α : Type*} {L : List α} {x y : α} (hn : L.Nodup) (hl : 2 ≤ L.length)
    (hx : L.head? = some x) (hy : L.getLast? = some y) : x ≠ y := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hy
  simp only [Option.some.injEq] at hx hy
  subst hx hy
  intro e
  have := (hn.getElem_inj_iff).mp e
  omega

/-- Structure of a nine-vertex even prism. -/
theorem S13A_Qstruct {V : Type*} [Fintype V] (S : SimpleGraph V)
    (hS : IsNineVertexEvenPrism S) :
    ∃ a m b : Fin 3 → V,
      (∀ v, ∃ i, v = a i ∨ v = m i ∨ v = b i) ∧
      (∀ i w, S.Adj (m i) w → w = a i ∨ w = b i) ∧
      (∀ i w, S.Adj (a i) w → w ∈ [a 0, a 1, a 2, m i]) ∧
      (∀ i w, S.Adj (b i) w → w ∈ [b 0, b 1, b 2, m i]) ∧
      (∀ i, ¬ S.Adj (a i) (b i)) ∧
      (∀ i j, ¬ S.Adj (m i) (m j)) := by
  obtain ⟨hcard, Q, ⟨hpr, hev⟩, hcov⟩ := hS
  have hge : ∀ i, 3 ≤ (Q i).length := by
    intro i
    have h2 := (hpr.1 i).2
    obtain ⟨k, hk⟩ := hev i
    omega
  have hnd : (Q 0 ++ Q 1 ++ Q 2).Nodup := by
    simp only [List.nodup_append]
    refine ⟨⟨(hpr.1 0).1.2.1, (hpr.1 1).1.2.1, ?_⟩, (hpr.1 2).1.2.1, ?_⟩
    · intro x hx y hy e; subst e; exact hpr.2.1 0 1 (by decide) x hx hy
    · intro x hx y hy e; subst e
      rcases List.mem_append.mp hx with hx | hx
      · exact hpr.2.1 0 2 (by decide) x hx hy
      · exact hpr.2.1 1 2 (by decide) x hx hy
  have hle := hnd.length_le_card
  rw [hcard] at hle
  simp only [List.length_append] at hle
  have h3 : ∀ i, ∃ x y z, Q i = [x, y, z] := by
    intro i
    apply List.length_eq_three.mp
    have := hge 0; have := hge 1; have := hge 2
    fin_cases i <;> simp <;> omega
  choose a m b hQ using h3
  have hT : ∀ i, a i ≠ m i ∧ m i ≠ b i ∧ a i ≠ b i ∧ S.Adj (a i) (m i) ∧ S.Adj (m i) (b i) ∧
      ¬ S.Adj (a i) (b i) := by
    intro i
    have := (hpr.1 i).1
    rw [hQ i] at this
    exact S13A_three this
  have cross : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ y ∈ Q j, S.Adj x y →
      (x = a i ∧ y = a j) ∨ (x = b i ∧ y = b j) := by
    intro i j hij x hx y hy h
    have := (hpr.2.2 i j hij x hx y hy).mp h
    rw [hQ i, hQ j] at this
    simpa [eq_comm] using this
  have memQ : ∀ i, a i ∈ Q i ∧ m i ∈ Q i ∧ b i ∈ Q i := by
    intro i; rw [hQ i]; simp
  have cov : ∀ v, ∃ i, v = a i ∨ v = m i ∨ v = b i := by
    intro v
    obtain ⟨i, hi⟩ := hcov v
    rw [hQ i] at hi
    simp at hi
    exact ⟨i, hi⟩
  have locate : ∀ i w, w = a i ∨ w = m i ∨ w = b i → w ∈ Q i := by
    intro i w hw
    rcases hw with rfl | rfl | rfl
    · exact (memQ i).1
    · exact (memQ i).2.1
    · exact (memQ i).2.2
  refine ⟨a, m, b, cov, ?_, ?_, ?_, fun i => (hT i).2.2.2.2.2, ?_⟩
  · intro i w hw
    obtain ⟨j, hj⟩ := cov w
    by_cases hij : i = j
    · subst hij
      rcases hj with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hw (S.irrefl)
      · exact Or.inr rfl
    · rcases cross i j hij _ (memQ i).2.1 w (locate j w hj) hw with h | h
      · exact absurd h.1.symm (hT i).1
      · exact absurd h.1 (hT i).2.1
  · intro i w hw
    obtain ⟨j, hj⟩ := cov w
    by_cases hij : i = j
    · subst hij
      rcases hj with rfl | rfl | rfl
      · exact absurd hw (S.irrefl)
      · simp
      · exact absurd hw (hT i).2.2.2.2.2
    · rcases cross i j hij _ (memQ i).1 w (locate j w hj) hw with h | h
      · rw [h.2]; fin_cases j <;> simp
      · exact absurd h.1 (hT i).2.2.1
  · intro i w hw
    obtain ⟨j, hj⟩ := cov w
    by_cases hij : i = j
    · subst hij
      rcases hj with rfl | rfl | rfl
      · exact absurd hw.symm (hT i).2.2.2.2.2
      · simp
      · exact absurd hw (S.irrefl)
    · rcases cross i j hij _ (memQ i).2.2 w (locate j w hj) hw with h | h
      · exact absurd h.1.symm (hT i).2.2.1
      · rw [h.2]; fin_cases j <;> simp
  · intro i j hij
    by_cases e : i = j
    · subst e; exact S.irrefl hij
    · rcases cross i j e _ (memQ i).2.1 _ (memQ j).2.1 hij with h | h
      · exact (hT i).1 h.1.symm
      · exact (hT i).2.1 h.1

/-- Facts about a long prism with all paths of odd length. -/
theorem S13A_Pfacts {V : Type*} (G : SimpleGraph V) (hP : ContainsLongOddPrism G) :
    ∃ (h l : Fin 3 → V) (i0 : Fin 3) (u1 u2 : V),
      (∀ i j, i ≠ j → G.Adj (h i) (h j)) ∧ (∀ i j, i ≠ j → G.Adj (l i) (l j)) ∧
      (∀ i j, i ≠ j → h i ≠ h j) ∧ (∀ i j, i ≠ j → l i ≠ l j) ∧ (∀ i j, h i ≠ l j) ∧
      (∀ i, u1 ≠ h i ∧ u1 ≠ l i) ∧ (∀ i, u2 ≠ h i ∧ u2 ≠ l i) ∧ G.Adj u1 u2 ∧
      (∀ j, j ≠ i0 → ¬ G.Adj u1 (h j) ∧ ¬ G.Adj u1 (l j)) := by
  obtain ⟨P, ⟨hpr, i0, hi0⟩, hodd⟩ := hP
  have h4 : 4 ≤ (P i0).length := by
    obtain ⟨k, hk⟩ := hodd i0; omega
  have hex : ∀ i, ∃ x y, (P i).head? = some x ∧ (P i).getLast? = some y := by
    intro i
    have h2 := (hpr.1 i).2
    refine ⟨(P i)[0], (P i)[(P i).length - 1], ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  choose h l hh hl using hex
  have memh : ∀ i, h i ∈ P i := fun i => List.mem_of_mem_head? (hh i)
  have meml : ∀ i, l i ∈ P i := fun i => List.mem_of_getLast? (hl i)
  have cross : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j,
      (G.Adj x y ↔ (x = h i ∧ y = h j) ∨ (x = l i ∧ y = l j)) := by
    intro i j hij x hx y hy
    rw [hpr.2.2 i j hij x hx y hy, hh i, hh j, hl i, hl j]
    simp [eq_comm]
  have hd : ∀ i j, i ≠ j → ∀ x, x ∈ P i → x ∉ P j := hpr.2.1
  have hnd := (hpr.1 i0).1.2.1
  have hlen := (hpr.1 i0).1
  have e0 : (P i0)[0] = h i0 := by
    have := hh i0
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  have eL : (P i0)[(P i0).length - 1] = l i0 := by
    have := hl i0
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  have m1 : (P i0)[1] ∈ P i0 := List.getElem_mem _
  have m2 : (P i0)[2] ∈ P i0 := List.getElem_mem _
  have ne_idx : ∀ (p q : ℕ) (hp : p < (P i0).length) (hq : q < (P i0).length), p ≠ q →
      (P i0)[p] ≠ (P i0)[q] := by
    intro p q hp hq hpq e
    exact hpq ((hnd.getElem_inj_iff).mp e)
  have uprop : ∀ (p : ℕ) (hp : p < (P i0).length), 1 ≤ p → p + 1 < (P i0).length →
      ∀ i, (P i0)[p] ≠ h i ∧ (P i0)[p] ≠ l i := by
    intro p hp h1 h2 i
    by_cases e : i = i0
    · subst e
      rw [← e0, ← eL]
      exact ⟨ne_idx _ _ _ _ (by omega), ne_idx _ _ _ _ (by omega)⟩
    · refine ⟨fun q => hd i0 i (Ne.symm e) _ (List.getElem_mem _) (q ▸ memh i),
        fun q => hd i0 i (Ne.symm e) _ (List.getElem_mem _) (q ▸ meml i)⟩
  refine ⟨h, l, i0, (P i0)[1], (P i0)[2], ?_, ?_, ?_, ?_, ?_, uprop 1 _ le_rfl (by omega),
    uprop 2 _ (by omega) (by omega), ?_, ?_⟩
  · intro i j hij; exact (cross i j hij _ (memh i) _ (memh j)).mpr (Or.inl ⟨rfl, rfl⟩)
  · intro i j hij; exact (cross i j hij _ (meml i) _ (meml j)).mpr (Or.inr ⟨rfl, rfl⟩)
  · intro i j hij e; exact hd i j hij _ (memh i) (e ▸ memh j)
  · intro i j hij e; exact hd i j hij _ (meml i) (e ▸ meml j)
  · intro i j e
    by_cases hij : i = j
    · subst hij
      exact S13A_hd_ne_last (hpr.1 i).1.2.1 (hpr.1 i).2 (hh i) (hl i) e
    · exact hd i j hij _ (memh i) (e ▸ meml j)
  · have := (hlen.2.2 ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (by simp)
    simpa using this
  · intro j hj
    have hu := uprop 1 (by omega) le_rfl (by omega) i0
    constructor
    · intro hA
      rcases (cross i0 j (Ne.symm hj) _ m1 _ (memh j)).mp hA with q | q
      · exact hu.1 q.1
      · exact hu.2 q.1
    · intro hA
      rcases (cross i0 j (Ne.symm hj) _ m1 _ (meml j)).mp hA with q | q
      · exact hu.1 q.1
      · exact hu.2 q.1

theorem S13A_others (i : Fin 3) : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hP : SPGT.ContainsLongOddPrism G) :
    ¬ SPGT.IsNineVertexEvenPrism G ∧ ¬ SPGT.IsNineVertexEvenPrism Gᶜ := by
  obtain ⟨h, l, i0, u1, u2, hth, htl, hneh, hnel, hhl, hu1, hu2, hadj, hfar⟩ :=
    S13A_Pfacts G hP
  constructor
  · intro hS
    obtain ⟨a, m, b, cov, nbm, -, -, hab, hmm⟩ := S13A_Qstruct G hS
    -- a vertex in a triangle is not a middle vertex
    have nomid : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ∀ i, x ≠ m i := by
      intro x y z hxy hxz hyz i e
      subst e
      rcases nbm i y hxy with rfl | rfl <;> rcases nbm i z hxz with rfl | rfl
      · exact G.irrefl hyz
      · exact hab i hyz
      · exact hab i hyz.symm
      · exact G.irrefl hyz
    have hend : ∀ i p, h i ≠ m p ∧ l i ≠ m p := by
      intro i p
      obtain ⟨j, k, hj, hk, hjk⟩ := S13A_others i
      exact ⟨nomid _ _ _ (hth i j (Ne.symm hj)) (hth i k (Ne.symm hk)) (hth j k hjk) p,
        nomid _ _ _ (htl i j (Ne.symm hj)) (htl i k (Ne.symm hk)) (htl j k hjk) p⟩
    have inAB : ∀ v, (∀ p, v ≠ m p) → v ∈ [a 0, a 1, a 2, b 0, b 1, b 2] := by
      intro v hv
      obtain ⟨i, hi⟩ := cov v
      rcases hi with rfl | e | rfl
      · fin_cases i <;> simp
      · exact absurd e (hv i)
      · fin_cases i <;> simp
    have ismid : ∀ u, (∀ i, u ≠ h i ∧ u ≠ l i) → ∃ p, u = m p := by
      intro u hu
      by_contra hc
      push Not at hc
      have hnd : [h 0, h 1, h 2, l 0, l 1, l 2, u].Nodup := by
        have := hneh; have := hnel
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨⟨hneh 0 1 (by decide), hneh 0 2 (by decide), hhl 0 0, hhl 0 1, hhl 0 2,
          fun e => (hu 0).1 e.symm⟩,
          ⟨hneh 1 2 (by decide), hhl 1 0, hhl 1 1, hhl 1 2, fun e => (hu 1).1 e.symm⟩,
          ⟨hhl 2 0, hhl 2 1, hhl 2 2, fun e => (hu 2).1 e.symm⟩,
          ⟨hnel 0 1 (by decide), hnel 0 2 (by decide), fun e => (hu 0).2 e.symm⟩,
          ⟨hnel 1 2 (by decide), fun e => (hu 1).2 e.symm⟩,
          fun e => (hu 2).2 e.symm, fun e => e, List.nodup_nil⟩
      have hsub : [h 0, h 1, h 2, l 0, l 1, l 2, u] ⊆ [a 0, a 1, a 2, b 0, b 1, b 2] := by
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact inAB _ (fun p => (hend 0 p).1)
        · exact inAB _ (fun p => (hend 1 p).1)
        · exact inAB _ (fun p => (hend 2 p).1)
        · exact inAB _ (fun p => (hend 0 p).2)
        · exact inAB _ (fun p => (hend 1 p).2)
        · exact inAB _ (fun p => (hend 2 p).2)
        · exact inAB _ hc
      have := S13A_len_le hnd hsub
      simp at this
    obtain ⟨p, rfl⟩ := ismid u1 hu1
    obtain ⟨q, rfl⟩ := ismid u2 hu2
    exact hmm p q hadj
  · intro hS
    obtain ⟨a, m, b, cov, nbm, nba, nbb, -, -⟩ := S13A_Qstruct Gᶜ hS
    have deg : ∀ v (L : List V), L.Nodup → (∀ w ∈ L, Gᶜ.Adj v w) → L.length ≤ 3 := by
      intro v L hL hadjL
      obtain ⟨i, hi⟩ := cov v
      rcases hi with rfl | rfl | rfl
      · have hnd : (a i :: L).Nodup :=
          List.nodup_cons.mpr ⟨fun hm => Gᶜ.irrefl (hadjL _ hm), hL⟩
        have hsub : (a i :: L) ⊆ [a 0, a 1, a 2, m i] := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · fin_cases i <;> simp
          · exact nba i w (hadjL w hw)
        have := S13A_len_le hnd hsub
        simp at this; omega
      · have hsub : L ⊆ [a i, b i] := by
          intro w hw
          rcases nbm i w (hadjL w hw) with rfl | rfl <;> simp
        have := S13A_len_le hL hsub
        simp at this; omega
      · have hnd : (b i :: L).Nodup :=
          List.nodup_cons.mpr ⟨fun hm => Gᶜ.irrefl (hadjL _ hm), hL⟩
        have hsub : (b i :: L) ⊆ [b 0, b 1, b 2, m i] := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · fin_cases i <;> simp
          · exact nbb i w (hadjL w hw)
        have := S13A_len_le hnd hsub
        simp at this; omega
    obtain ⟨j, k, hj, hk, hjk⟩ := S13A_others i0
    have hnd : [h j, l j, h k, l k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨hhl j j, hneh j k hjk, hhl j k⟩, ⟨fun e => hhl k j e.symm, hnel j k hjk⟩,
        hhl k k, fun e => e, List.nodup_nil⟩
    have hall : ∀ w ∈ [h j, l j, h k, l k], Gᶜ.Adj u1 w := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rw [SimpleGraph.compl_adj]
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨(hu1 j).1, (hfar j hj).1⟩
      · exact ⟨(hu1 j).2, (hfar j hj).2⟩
      · exact ⟨(hu1 k).1, (hfar k hk).1⟩
      · exact ⟨(hu1 k).2, (hfar k hk).2⟩
    have := deg u1 _ hnd hall
    simp at this
