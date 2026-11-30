-- Prove2me | solution 2 for SPGT.S58.enlargement_K33_not_small
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:08:00.820719+00:00
-- url     : https://prove2.me/submissions/1f805feb-7e5b-4605-89ab-c7d68ea9084b

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

open SPGT StrongPerfectGraph.Main

theorem S58a_mem_tail_dropLast {α : Type*} (L : List α) (t : ℕ) (h1 : 0 < t)
    (h2 : t + 1 < L.length) : L[t] ∈ L.tail.dropLast := by
  have hlt : t - 1 < L.tail.dropLast.length := by simp; omega
  have := List.getElem_mem hlt
  rw [List.getElem_dropLast, List.getElem_tail] at this
  simpa [Nat.sub_add_cancel h1] using this

theorem S58a_end_of_not_interior {α : Type*} (L : List α) (p q : α) (hp : L.head? = some p)
    (hq : L.getLast? = some q) (t : ℕ) (ht : t < L.length)
    (h : L[t] ∉ L.tail.dropLast) : L[t] = p ∨ L[t] = q := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · left
    rw [List.head?_eq_getElem?] at hp
    simp only [List.getElem?_eq_getElem ht, Option.some.injEq] at hp
    exact hp
  · by_cases hl : t + 1 < L.length
    · exact absurd (S58a_mem_tail_dropLast L t hpos hl) h
    · right
      have ht' : t = L.length - 1 := by omega
      rw [List.getLast?_eq_getElem?] at hq
      subst ht'
      simp only [List.getElem?_eq_getElem ht, Option.some.injEq] at hq
      exact hq

theorem S58a_pair_eq {α : Type*} (y1 y2 p q : α) (hne : y1 ≠ y2) (h1 : y1 = p ∨ y1 = q)
    (h2 : y2 = p ∨ y2 = q) : s(y1, y2) = s(p, q) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

theorem S58a_ends_eq {α : Type*} (L M : List α) (p q p' q' : α)
    (hp : L.head? = some p) (hq : L.getLast? = some q)
    (hp' : M.head? = some p') (hq' : M.getLast? = some q')
    (hLM : ∀ z ∈ L.tail.dropLast, z ∉ M) (hML : ∀ z ∈ M.tail.dropLast, z ∉ L)
    (t r : ℕ) (ht : t + 1 < L.length) (hr : r + 1 < M.length) (hne : L[t] ≠ L[t+1])
    (hf : s(L[t], L[t+1]) = s(M[r], M[r+1])) : s(p, q) = s(p', q') := by
  -- every endpoint of the edge is an end of L and an end of M
  have key : ∀ y, y ∈ s(L[t], L[t+1]) → (y = p ∨ y = q) ∧ (y = p' ∨ y = q') := by
    intro y hy
    have hyM := hy
    rw [hf] at hyM
    constructor
    · rcases Sym2.mem_iff.mp hy with rfl | rfl
      · refine S58a_end_of_not_interior L p q hp hq t (by omega) ?_
        intro hin
        rcases Sym2.mem_iff.mp hyM with h | h
        · exact hLM _ hin (h ▸ List.getElem_mem _)
        · exact hLM _ hin (h ▸ List.getElem_mem _)
      · refine S58a_end_of_not_interior L p q hp hq (t+1) ht ?_
        intro hin
        rcases Sym2.mem_iff.mp hyM with h | h
        · exact hLM _ hin (h ▸ List.getElem_mem _)
        · exact hLM _ hin (h ▸ List.getElem_mem _)
    · have hyL : y ∈ L := by
        rcases Sym2.mem_iff.mp hy with rfl | rfl <;> exact List.getElem_mem _
      rcases Sym2.mem_iff.mp hyM with rfl | rfl
      · exact S58a_end_of_not_interior M p' q' hp' hq' r (by omega) (fun hin => hML _ hin hyL)
      · exact S58a_end_of_not_interior M p' q' hp' hq' (r+1) hr (fun hin => hML _ hin hyL)
  have k1 := key (L[t]) (Sym2.mem_mk_left _ _)
  have k2 := key (L[t+1]) (Sym2.mem_mk_right _ _)
  rw [← S58a_pair_eq _ _ p q hne k1.1 k2.1, ← S58a_pair_eq _ _ p' q' hne k1.2 k2.2]

theorem S58a_edge_lt {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W']
    [DecidableEq W'] (J : SimpleGraph W) (J' : SimpleGraph W') (h : IsEnlargement J J') :
    J.edgeSet.ncard < J'.edgeSet.ncard := by
  classical
  obtain ⟨-, φ, T, hφ, hT, hdisj, a, b, hab, hnot⟩ := h
  let tE : List W' → Set (Sym2 W') := fun L =>
    {f | ∃ t, ∃ h : t + 1 < L.length, f = s(L[t], L[t+1])}
  let E : Sym2 W → Set (Sym2 W') := fun e =>
    {f | ∃ u v, s(u, v) = e ∧ J.Adj u v ∧ f ∈ tE (T u v)}
  have hlen : ∀ u v, J.Adj u v → 1 < (T u v).length := by
    intro u v huv
    obtain ⟨⟨hne, -, -⟩, hh, hl, -, -⟩ := hT u v huv
    by_contra hc
    have h1 : (T u v).length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    rw [hx] at hh hl
    simp at hh hl
    exact huv.ne (hφ (hh.symm.trans hl))
  have hEsub : ∀ e, E e ⊆ J'.edgeSet \ {s(a, b)} := by
    rintro e f ⟨u, v, -, huv, t, ht, rfl⟩
    obtain ⟨⟨-, -, hch⟩, -⟩ := hT u v huv
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet]
      exact List.isChain_iff_getElem.mp hch t ht
    · intro hf
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hf
      apply hnot u v huv t ht
      rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem ht, h1, h2]
        exact ⟨rfl, rfl⟩
      · right; rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem ht, h1, h2]
        exact ⟨rfl, rfl⟩
  have hEne : ∀ e ∈ J.edgeSet, (E e).Nonempty := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      exact ⟨_, u, v, rfl, he, 0, hlen u v he, rfl⟩
  have hEdisj : ∀ e e' f, f ∈ E e → f ∈ E e' → e = e' := by
    rintro e e' f ⟨u, v, rfl, huv, t, ht, rfl⟩ ⟨w, x, rfl, hwx, r, hr, hf⟩
    by_contra hne
    obtain ⟨⟨-, -, hch⟩, hp, hq, -, -⟩ := hT u v huv
    obtain ⟨-, hp', hq', -, -⟩ := hT w x hwx
    have hadj : J'.Adj (T u v)[t] (T u v)[t+1] := List.isChain_iff_getElem.mp hch t ht
    have := S58a_ends_eq (T u v) (T w x) _ _ _ _ hp hq hp' hq'
      (hdisj u v w x huv hwx hne) (hdisj w x u v hwx huv (Ne.symm hne)) t r ht hr hadj.ne hf
    apply hne
    rw [← Sym2.map_mk, ← Sym2.map_mk] at this
    exact Sym2.map.injective hφ this
  let g : Sym2 W → Sym2 W' := fun e => if h : (E e).Nonempty then h.some else s(a, b)
  have hg : ∀ e ∈ J.edgeSet, g e ∈ E e := by
    intro e he
    simp only [g, dif_pos (hEne e he)]
    exact (hEne e he).some_mem
  have hle : J.edgeSet.ncard ≤ (J'.edgeSet \ {s(a, b)}).ncard :=
    Set.ncard_le_ncard_of_injOn g (fun e he => hEsub e (hg e he))
      (fun e he e' he' hee => hEdisj e e' (g e) (hg e he) (hee ▸ hg e' he')) (Set.toFinite _)
  exact lt_of_le_of_lt hle (Set.ncard_sdiff_singleton_lt_of_mem hab (Set.toFinite _))

theorem S58a_ncard_iso {W W' : Type*} [Fintype W] [Fintype W'] (G : SimpleGraph W)
    (H : SimpleGraph W') (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]
  exact e.card_edgeFinset_eq

theorem S58a_K33_edges : K33.edgeSet.ncard = 9 := by
  let _ : DecidableRel K33.Adj := fun a b =>
    decidable_of_iff ((a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft))
      (by simp [completeBipartiteGraph])
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide

theorem S58a_K4_edges : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide

theorem solution {W' : Type*} [Fintype W'] [DecidableEq W']
    (J' : SimpleGraph W') (h : IsEnlargement K33 J') : ¬ IsK4Graph J' ∧ ¬ IsK33Graph J' := by
  have hlt := S58a_edge_lt K33 J' h
  rw [S58a_K33_edges] at hlt
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · rw [S58a_ncard_iso _ _ e, S58a_K4_edges] at hlt; omega
  · rw [S58a_ncard_iso _ _ e, S58a_K33_edges] at hlt; omega
