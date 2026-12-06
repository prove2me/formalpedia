-- Prove2me | solution 1 for CharonChurn.Main.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:27:30.774303+00:00
-- url     : https://prove2.me/submissions/1a85c283-1aab-4772-addd-8e805e49ec21

import Mathlib
import Definitions.hex_29.hex_c5.Def_CharonChurn_Main_Connectivity

namespace CharonChurn.Main

namespace L6Proof

open Classical

variable {α : Type*} [DecidableEq α]

theorem kappa_le (G : SimpleGraph α) (S : Finset α) (k : ℕ)
    (h : ∃ Z ⊆ S, Z.card = k ∧ IsSeparating G S Z) : kappa G S ≤ k := by
  unfold kappa
  exact Nat.find_min' _ h

theorem kappa_spec (G : SimpleGraph α) (S : Finset α) :
    ∃ Z ⊆ S, Z.card = kappa G S ∧ IsSeparating G S Z := by
  have h0 : ∃ k, ∃ Z ⊆ S, Z.card = k ∧ IsSeparating G S Z :=
    ⟨S.card, S, Finset.Subset.refl S, rfl, Or.inr (by simp)⟩
  unfold kappa
  exact Nat.find_spec h0

theorem lemma_6 (G : SimpleGraph α) (S A : Finset α) (hA : A ⊆ S) :
    (kappa G S : ℤ) - A.card ≤ kappa G (S \ A) ∧
    (∀ hS : S.Nonempty, kappa G S ≤ minDegree G S hS) ∧
    (A.card < kappa G S →
      (G.induce (↑(S \ A) : Set α)).Connected ∧ 2 ≤ (S \ A).card) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Z, hZ, hZc, hsep⟩ := kappa_spec G (S \ A)
    have hdisj : Disjoint Z A := by
      rw [Finset.disjoint_left]
      intro x hx hxA
      exact (Finset.mem_sdiff.mp (hZ hx)).2 hxA
    have hle : kappa G S ≤ (Z ∪ A).card := by
      apply kappa_le
      refine ⟨Z ∪ A, Finset.union_subset (hZ.trans Finset.sdiff_subset) hA, rfl, ?_⟩
      have : S \ (Z ∪ A) = (S \ A) \ Z := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      unfold IsSeparating at hsep ⊢
      rw [this]
      exact hsep
    rw [Finset.card_union_of_disjoint hdisj, hZc] at hle
    omega
  · intro hS
    obtain ⟨v, hvS, hv⟩ := Finset.exists_mem_eq_inf' hS (fun v => (nbrsIn G S v).card)
    unfold minDegree
    rw [hv]
    apply kappa_le
    refine ⟨nbrsIn G S v, ?_, rfl, ?_⟩
    · intro x hx
      unfold nbrsIn at hx
      exact (Finset.mem_filter.mp hx).1
    · unfold IsSeparating
      by_cases hc : (S \ nbrsIn G S v).card ≤ 1
      · exact Or.inr hc
      · left
        intro hconn
        have hvmem : v ∈ S \ nbrsIn G S v := by
          rw [Finset.mem_sdiff]
          refine ⟨hvS, fun h => ?_⟩
          unfold nbrsIn at h
          exact G.irrefl (Finset.mem_filter.mp h).2
        obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (s := S \ nbrsIn G S v) (by omega) v
        have hreach := hconn.preconnected ⟨v, by simpa using hvmem⟩ ⟨u, by simpa using hu⟩
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => exact huv rfl
        | @cons a w c h q =>
          have hadj : G.Adj v w.1 := h
          have hw : w.1 ∈ S \ nbrsIn G S v := by simpa using w.2
          rw [Finset.mem_sdiff] at hw
          apply hw.2
          unfold nbrsIn
          exact Finset.mem_filter.mpr ⟨hw.1, hadj⟩
  · intro hlt
    by_contra hcon
    have : kappa G S ≤ A.card := by
      apply kappa_le
      refine ⟨A, hA, rfl, ?_⟩
      unfold IsSeparating
      by_contra h
      push_neg at h
      exact hcon ⟨h.1, by omega⟩
    omega

end L6Proof

end CharonChurn.Main

open CharonChurn.Main in
theorem solution {α : Type*} [DecidableEq α] (G : SimpleGraph α) (S A : Finset α) (hA : A ⊆ S) :
    (kappa G S : ℤ) - A.card ≤ kappa G (S \ A) ∧
    (∀ hS : S.Nonempty, kappa G S ≤ minDegree G S hS) ∧
    (A.card < kappa G S →
      (G.induce (↑(S \ A) : Set α)).Connected ∧ 2 ≤ (S \ A).card) :=
  L6Proof.lemma_6 G S A hA

