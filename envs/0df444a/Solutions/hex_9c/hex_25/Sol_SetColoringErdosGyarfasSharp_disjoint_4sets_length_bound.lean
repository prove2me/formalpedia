-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.disjoint_4sets_length_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:00:02.927132+00:00
-- url     : https://prove2.me/submissions/81cfdc9e-9701-47b6-b925-9f665b6bf96c

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp
theorem solution {n : Nat} :
    ∀ (H : List (Fin n → Bool)),
    (∀ e, e ∈ H → countFin n e = 4) →
    (∀ i j (hi : i < H.length) (hj : j < H.length), i < j →
      ∀ v : Fin n, ¬ (H[i] v = true ∧ H[j] v = true)) →
    4 * H.length ≤ countFin n (unionMemFin H) := by
  intro H
  induction H with
  | nil => intro _ _; exact Nat.zero_le _
  | cons e S ih =>
    intro h4 hdis
    have h4' : ∀ x, x ∈ S → countFin n x = 4 := fun x hx => h4 x (by simp [hx])
    have hdis' : ∀ i j (hi : i < S.length) (hj : j < S.length), i < j → ∀ v : Fin n, ¬ (S[i] v = true ∧ S[j] v = true) := by
      intro i j hi hj hij v
      have := hdis (i+1) (j+1) (by simp; omega) (by simp; omega) (by omega) v
      simpa using this
    have he : countFin n e = 4 := h4 e (by simp)
    have hdj : ∀ v, ¬ (e v = true ∧ unionMemFin S v = true) := by
      intro v ⟨h1, h2⟩
      simp only [unionMemFin, List.any_eq_true] at h2
      obtain ⟨x, hx, hxv⟩ := h2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := hdis 0 (j+1) (by simp) (by simp; omega) (by omega) v
      simp at this
      have := this h1
      simp_all
    have hadd : countFin n (unionMemFin (e :: S)) = countFin n e + countFin n (unionMemFin S) := by
      unfold countFin sumFin
      rw [← sumNat_add]
      apply sumNat_congr
      intro i hi
      simp only [hi, ↓reduceDIte, unionMemFin, List.any_cons]
      have := hdj ⟨i, hi⟩
      simp only [unionMemFin] at this
      by_cases h1 : e ⟨i, hi⟩ = true <;> by_cases h2 : S.any (fun e => e ⟨i, hi⟩) = true <;> simp_all
    have := ih h4' hdis'
    rw [hadd]; simp only [List.length_cons]; omega
