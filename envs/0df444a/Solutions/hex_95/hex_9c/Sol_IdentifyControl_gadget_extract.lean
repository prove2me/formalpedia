-- Prove2me | solution 1 for IdentifyControl.gadget_extract
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:01:49.395573+00:00
-- url     : https://prove2.me/submissions/bb936aba-8482-4207-903e-abfc7e5f7afc

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX
import Theorems.hex_3e.hex_b4.Thm_IdentifyControl_claim_6_3

set_option autoImplicit false

/-! # The counting steps of the proof of Theorem 6.2 -/

namespace IdentifyControl
open SCX

/-- A set cover of size `c` gives an identifying set of size `k + ℓ c`
(arXiv:2602.16311v1, proof of Theorem 6.2, p. 18, "there is an identifying set for `X` of size
`k + ℓ · m*`"). -/
theorem gadget_build {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (C : Finset (Fin r)) (hC : ∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) :
    ∃ S : Finset (Arc n r), IsIdentifying (Xsc fam) S ∧ S.card = kk n + ll n * C.card := by
  classical
  let A : Finset (Arc n r) := (Finset.univ : Finset (Fin (kk n))).map ⟨Sum.inr, Sum.inr_injective⟩
  let B : Finset (Arc n r) := (C ×ˢ (Finset.univ : Finset (Fin (ll n)))).map ⟨Sum.inl, Sum.inl_injective⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_map, Function.Embedding.coeFn_mk] at hxA hxB
    obtain ⟨_, _, rfl⟩ := hxA
    obtain ⟨_, _, h⟩ := hxB
    exact Sum.inl_ne_inr h
  refine ⟨A.disjUnion B hdisj, ?_, ?_⟩
  · rw [claim_6_3 fam hcov]
    refine ⟨fun j => ?_, fun i u => ?_⟩
    · apply Finset.mem_disjUnion.2; left
      simp [A]
    · obtain ⟨T, hT, hu⟩ := hC u
      refine ⟨T, hu, ?_⟩
      apply Finset.mem_disjUnion.2; right
      simp only [B, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨(T, i), by simp [hT], rfl⟩
  · rw [Finset.card_disjUnion]
    simp [A, B, Finset.card_product, mul_comm]

/-- An identifying set `S` contains, in some copy `i`, a set cover `C` with `ℓ |C| + k ≤ |S|`
(arXiv:2602.16311v1, proof of Theorem 6.2, p. 18–19, the sets `S'_i` and the pigeonhole step). -/
theorem gadget_extract {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (S : Finset (Arc n r)) (hS : IsIdentifying (Xsc fam) S) :
    ∃ C : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) ∧ ll n * C.card + kk n ≤ S.card := by
  classical
  obtain ⟨hj, hc⟩ := (claim_6_3 fam hcov S).1 hS
  let Ci : Fin (ll n) → Finset (Fin r) := fun i => Finset.univ.filter (fun T => Sum.inl (T, i) ∈ S)
  have hcover : ∀ i u, ∃ T ∈ Ci i, u ∈ fam T := fun i u => by
    obtain ⟨T, hu, hT⟩ := hc i u
    exact ⟨T, by simp [Ci, hT], hu⟩
  have hne : (Finset.univ : Finset (Fin (ll n))).Nonempty :=
    ⟨⟨0, by unfold ll; positivity⟩, Finset.mem_univ _⟩
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => (Ci i).card) hne
  refine ⟨Ci i0, hcover i0, ?_⟩
  -- the left arcs of `S`
  let L : Finset (Fin r × Fin (ll n)) := Finset.univ.filter (fun p => Sum.inl p ∈ S)
  have hL : L.card = ∑ i, (Ci i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨h1, h2⟩ := hp
      simp only [Ci, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h2]; exact h1
    · intro p hp q hq h
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
    · intro T hT
      simp only [Ci, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact ⟨(T, i), by simp [L, hT], rfl⟩
  have hsum : ll n * (Ci i0).card ≤ ∑ i, (Ci i).card := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (Ci i).card) (Ci i0).card
      (fun i _ => hmin i (Finset.mem_univ _))
    simpa using this
  have hdisj : Disjoint (L.map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset (Fin (kk n))).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hxA hxB
    obtain ⟨_, _, rfl⟩ := hxA
    obtain ⟨_, _, h⟩ := hxB
    exact Sum.inr_ne_inl h
  have hsub : (L.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
      ((Finset.univ : Finset (Fin (kk n))).map ⟨Sum.inr, Sum.inr_injective⟩) hdisj ⊆ S := by
    intro x hx
    rcases Finset.mem_disjUnion.1 hx with h | h
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h
      obtain ⟨p, hp, rfl⟩ := h
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h
      obtain ⟨j, _, rfl⟩ := h
      exact hj j
  have := Finset.card_le_card hsub
  rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map, Finset.card_univ,
    Fintype.card_fin] at this
  omega

end IdentifyControl

open IdentifyControl SCX

theorem solution {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (S : Finset (Arc n r)) (hS : IsIdentifying (Xsc fam) S) :
    ∃ C : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) ∧ ll n * C.card + kk n ≤ S.card :=
  IdentifyControl.gadget_extract fam hcov S hS
