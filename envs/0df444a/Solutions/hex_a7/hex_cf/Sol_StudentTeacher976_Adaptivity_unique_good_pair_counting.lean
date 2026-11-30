-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.unique_good_pair_counting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:05:37.858135+00:00
-- url     : https://prove2.me/submissions/6c7cc6f2-0fe1-4b6c-a9f3-b1bea8e1301b

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open scoped BigOperators Classical

/-- The counting after Claim 3.1, with exactly one selected good vertex per k-set.
The selection is combinatorial, without a computability assertion. -/
theorem solution {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (G : Finset α → α → Prop)
    (hunique : ∀ V ⊆ U, V.card = k → ∃! x, x ∈ V ∧ G (V.erase x) x) :
    U.card.choose k = ∑ S ∈ U.powersetCard (k - 1),
      (U.filter fun x => x ∉ S ∧ G S x).card := by
  classical
  let A := U.powersetCard (k - 1)
  let C := fun S : Finset α => U.filter fun x => x ∉ S ∧ G S x
  let P := A.sigma C
  have pair_info (p : (T : Finset α) × α) (hp : p ∈ P) :
      p.1 ⊆ U ∧ p.1.card = k - 1 ∧ p.2 ∈ U ∧ p.2 ∉ p.1 ∧ G p.1 p.2 := by
    simpa only [P, A, C, Finset.mem_sigma, Finset.mem_powersetCard,
      Finset.mem_filter, and_assoc] using hp
  have insert_info (p : (T : Finset α) × α) (hp : p ∈ P) :
      insert p.2 p.1 ⊆ U ∧ (insert p.2 p.1).card = k := by
    obtain ⟨hs, hc, hx, hn, _⟩ := pair_info p hp
    exact ⟨Finset.insert_subset hx hs, by rw [Finset.card_insert_of_notMem hn, hc]; omega⟩
  have herase (p : (T : Finset α) × α) (hp : p ∈ P) :
      (insert p.2 p.1).erase p.2 = p.1 := by
    exact Finset.erase_insert (pair_info p hp).2.2.2.1
  have hbij : P.card = (U.powersetCard k).card := by
    apply Finset.card_bij (fun p _ => insert p.2 p.1)
    · intro p hp
      exact Finset.mem_powersetCard.mpr (insert_info p hp)
    · intro p hp q hq heq
      obtain ⟨hVU, hVk⟩ := insert_info p hp
      have hx : p.2 ∈ insert p.2 p.1 ∧ G ((insert p.2 p.1).erase p.2) p.2 := by
        exact ⟨Finset.mem_insert_self _ _, by rw [herase p hp]; exact (pair_info p hp).2.2.2.2⟩
      have hy : q.2 ∈ insert p.2 p.1 ∧ G ((insert p.2 p.1).erase q.2) q.2 := by
        rw [heq, herase q hq]
        exact ⟨Finset.mem_insert_self _ _, (pair_info q hq).2.2.2.2⟩
      have hxy : p.2 = q.2 := (hunique _ hVU hVk).unique hx hy
      have hsets : p.1 = q.1 := by
        calc
          p.1 = (insert p.2 p.1).erase p.2 := (herase p hp).symm
          _ = (insert q.2 q.1).erase q.2 := by rw [heq, hxy]
          _ = q.1 := herase q hq
      cases p with
      | mk S x =>
        cases q with
        | mk T y =>
          dsimp at hsets hxy
          cases hsets
          cases hxy
          rfl
    · intro V hV
      obtain ⟨hVU, hVk⟩ := Finset.mem_powersetCard.mp hV
      obtain ⟨x, ⟨hx, hG⟩, _⟩ := hunique V hVU hVk
      refine ⟨⟨V.erase x, x⟩, ?_, Finset.insert_erase hx⟩
      simp only [P, A, C, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter]
      exact ⟨⟨(Finset.erase_subset x V).trans hVU,
        by simp [Finset.card_erase_of_mem hx, hVk]⟩,
        hVU hx, Finset.notMem_erase x V, hG⟩
  calc
    U.card.choose k = (U.powersetCard k).card := (Finset.card_powersetCard _ _).symm
    _ = P.card := hbij.symm
    _ = ∑ S ∈ A, (C S).card := Finset.card_sigma _ _
    _ = _ := rfl
