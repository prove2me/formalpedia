-- Prove2me | solution 1 for AcceptSubcube.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:43:05.276037+00:00
-- url     : https://prove2.me/submissions/8c71d59d-314a-407d-9b15-a6a32520eae8

import Mathlib
import Definitions.hex_3e.hex_f4.Def_AcceptSubcube_subcubeDim

open AcceptSubcube

theorem solution (k t : ℕ) (hk : 2 ≤ k) (ht : t ≤ k - 1) (P : (Fin k → Bool) → Bool)
    (hP : PredNontrivial P) :
    [HasPt t P,
      ∀ S : Finset (Fin k), S.card = t →
        ((Finset.univ.filter (fun y => P y = false)).image (fun y => fun i : S => y i)).card =
          2 ^ t,
      subcubeDim P ≤ k - t - 1,
      ∀ S : Finset (Fin k), S.card ≤ t → ∀ a : Fin k → Bool, ¬ AcceptsSubcube P S a].TFAE := by
  have key : ∀ S : Finset (Fin k), S.card = t →
      (((Finset.univ.filter (fun y => P y = false)).image (fun y => fun i : S => y i)).card =
          2 ^ t ↔ ∀ a : Fin k → Bool, ∃ y : Fin k → Bool, (∀ i ∈ S, y i = a i) ∧ P y = false) := by
    intro S hS
    have hc : Fintype.card (S → Bool) = 2 ^ t := by simp [hS]
    rw [← hc, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    constructor
    · intro h a
      obtain ⟨y, hy, hya⟩ := Finset.mem_image.1 (h (fun i => a i))
      exact ⟨y, fun i hi => congrFun hya ⟨i, hi⟩, (Finset.mem_filter.1 hy).2⟩
    · intro h b
      obtain ⟨y, hy, hP⟩ := h (fun i => if hi : i ∈ S then b ⟨i, hi⟩ else false)
      exact Finset.mem_image.2 ⟨y, by simpa using hP, funext fun i => by simpa [i.2] using hy i i.2⟩
  tfae_have 1 ↔ 2 := by
    constructor
    · intro h S hS; exact (key S hS).2 (h S hS)
    · intro h S hS; exact (key S hS).1 (h S hS)
  tfae_have 1 → 4 := by
    intro h S hS a hacc
    obtain ⟨S', hSS', hS'⟩ := Finset.exists_superset_card_eq hS (by simp; omega)
    obtain ⟨y, hy, hPy⟩ := h S' hS' a
    have := hacc y (fun i hi => hy i (hSS' hi))
    simp_all
  tfae_have 4 → 1 := by
    intro h S hS a
    by_contra hne
    push Not at hne
    exact h S hS.le a (fun y hy => by simpa using hne y hy)
  tfae_have 3 ↔ 4 := by
    unfold subcubeDim
    rw [Finset.sup_le_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]
    constructor
    · intro h S hS a hacc
      have := h S a hacc
      omega
    · intro h S a hacc
      have hSk := Finset.card_le_univ S
      rw [Fintype.card_fin] at hSk
      by_contra hlt
      exact h S (by omega) a hacc
  tfae_finish
