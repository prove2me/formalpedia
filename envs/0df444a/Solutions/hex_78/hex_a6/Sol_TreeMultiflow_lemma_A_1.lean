-- Prove2me | solution 1 for TreeMultiflow.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:10:52.817546+00:00
-- url     : https://prove2.me/submissions/ea9111e7-eea7-435a-8490-afb16b9d1636

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace TreeMultiflow

/-- **Lemma A.1 (packing lemma).**
Harb, *Improved Integrality Gap for Multicommodity Flow on Trees*, arXiv:2609.07949, Lemma A.1,
p.11: "Let u ≥ 1 be an integer. Any collection of indivisible items with positive integer sizes at
most six and total size at most 4u + 2 can be packed into at most u bins, each having total size at
most six, without splitting any item."

For a finite collection of items `I` with sizes `s i ∈ {1, …, 6}` and `Σ s ≤ 4u + 2`, there is an
assignment `β` of every item to one of `u` bins with total size at most six in every bin.

**Formalization Note.** An item is not split because `β` sends each item to a single bin. "At
most u bins" is an assignment into `Fin u`; bins that receive no item are allowed. -/
theorem _root_.solution (u : ℕ) (hu : 1 ≤ u) {I : Type*} [Fintype I] (s : I → ℕ)
    (hs : ∀ i, 1 ≤ s i ∧ s i ≤ 6) (htot : ∑ i, s i ≤ 4 * u + 2) :
    ∃ β : I → Fin u, ∀ k : Fin u, ∑ i ∈ Finset.univ.filter (fun i => β i = k), s i ≤ 6  := by
  classical
  have u0 : 0 < u := hu
  have key : ∀ J : Finset I, ∑ i ∈ J, s i ≤ 4 * u + 2 →
      ∃ β : I → Fin u, ∀ k : Fin u, ∑ i ∈ J.filter (fun i => β i = k), s i ≤ 6 := by
    intro J
    induction J using Finset.strongInduction with
    | H J ih =>
      intro hJ
      rcases J.eq_empty_or_nonempty with h | hne
      · exact ⟨fun _ => ⟨0, u0⟩, fun k => by simp [h]⟩
      obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image J s hne
      have split : (∑ i ∈ J.erase a, s i) + s a = ∑ i ∈ J, s i := Finset.sum_erase_add J s ha
      obtain ⟨β, hβ⟩ := ih (J.erase a) (Finset.erase_ssubset ha) (by omega)
      set load : Fin u → ℕ := fun k => ∑ i ∈ (J.erase a).filter (fun i => β i = k), s i with hload
      have fit : ∃ k, load k + s a ≤ 6 := by
        by_contra hc
        push Not at hc
        have tot : ∑ k, load k = ∑ i ∈ J.erase a, s i := by
          rw [hload]
          exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (β i)) s
        have sa := hs a
        have bound : ∀ m : ℕ, (∀ k, m ≤ load k) → u * m ≤ ∑ k, load k := by
          intro m hm
          have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hm k)
          simpa using h
        by_cases h3 : s a ≤ 3
        · have h := bound (7 - s a) (fun k => by have := hc k; omega)
          have : s a = 1 ∨ s a = 2 ∨ s a = 3 := by omega
          rcases this with e | e | e
          all_goals
            rw [e] at h
            omega
        · have each : ∀ k, s a ≤ load k := by
            intro k
            have nonempty : ((J.erase a).filter (fun i => β i = k)).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he
              have hk := hc k
              have : load k = 0 := by rw [hload]; simp only [he, Finset.sum_empty]
              omega
            obtain ⟨i, hi⟩ := nonempty
            have hi' := Finset.mem_of_mem_erase (Finset.mem_filter.1 hi).1
            exact le_trans (hmin i hi') (Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) hi)
          have h := bound (s a) each
          have : u * 4 ≤ u * s a := Nat.mul_le_mul_left u (by omega)
          omega
      obtain ⟨k0, hk0⟩ := fit
      refine ⟨Function.update β a k0, fun k => ?_⟩
      have same : (J.erase a).filter (fun i => Function.update β a k0 i = k) = (J.erase a).filter (fun i => β i = k) := by
        refine Finset.filter_congr (fun i hi => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have dec : J.filter (fun i => Function.update β a k0 i = k)
          = if k0 = k then insert a ((J.erase a).filter (fun i => β i = k)) else (J.erase a).filter (fun i => β i = k) := by
        conv_lhs => rw [← Finset.insert_erase ha, Finset.filter_insert, Function.update_self, same]
      rw [dec]
      split_ifs with h
      · rw [Finset.sum_insert (fun hm => Finset.notMem_erase a J (Finset.mem_filter.1 hm).1)]
        have := hk0
        rw [h] at this
        simp only [hload] at this
        omega
      · exact hβ k
  obtain ⟨β, hβ⟩ := key Finset.univ htot
  exact ⟨β, hβ⟩


end TreeMultiflow

