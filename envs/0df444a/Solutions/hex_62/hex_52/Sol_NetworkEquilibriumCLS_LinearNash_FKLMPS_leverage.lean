-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FKLMPS.leverage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:55:07.106663+00:00
-- url     : https://prove2.me/submissions/4dfe39be-d6ab-426d-9250-7b3cb6e87d71

import Theorems.hex_5d.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_dominated
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut

open Finset NetworkEquilibriumCLS.LinearNash

theorem ND_dom_set_aux {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
    (hb : LocalMaxCut w b) (q : Fin n) (S : Finset (Fin n)) (d : Bool)
    (hS : ∀ r ∈ S, b r = d)
    (hdom : ∑ r ∈ Sᶜ, symW w q r < ∑ r ∈ S, symW w q r) : b q = !d := by
  apply NetworkEquilibriumCLS.LinearNash.localMaxCut_dominated w b hb q S (!d)
  have h1 : S.filter (fun r => b r = !d) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro r hr; rw [hS r hr]; cases d <;> simp
  have h2 : S.filter (fun r => b r = !!d) = S := by
    apply Finset.filter_true_of_mem
    intro r hr; rw [hS r hr]; simp
  rw [h1, h2, Finset.sum_empty, zero_add]; exact hdom


theorem solution {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
    (hb : LocalMaxCut w b) (x : ℕ) (A : Fin n) (U D : ℕ → Bool → Fin n)
    (hU0 : ∀ k, ∑ r ∈ ({A} : Finset (Fin n))ᶜ, symW w (U 0 k) r < symW w (U 0 k) A)
    (hU : ∀ i, i < x → ∀ k, ∑ r ∈ ({D i k} : Finset (Fin n))ᶜ, symW w (U (i + 1) k) r <
      symW w (U (i + 1) k) (D i k))
    (hD : ∀ i, i ≤ x → ∀ k, ∑ r ∈ ({U i true, U i false} : Finset (Fin n))ᶜ, symW w (D i k) r <
      ∑ r ∈ ({U i true, U i false} : Finset (Fin n)), symW w (D i k) r) :
    ∀ i, i ≤ x → ∀ k, b (U i k) = !b A ∧ b (D i k) = b A := by
  have hDstep : ∀ i, i ≤ x → (∀ k, b (U i k) = !b A) → ∀ k, b (D i k) = b A := by
    intro i hi hu k
    have := ND_dom_set_aux w b hb (D i k) {U i true, U i false} (!b A)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [hu]) (hD i hi k)
    simpa using this
  intro i
  induction i with
  | zero =>
    intro hi
    have hu : ∀ k, b (U 0 k) = !b A := fun k =>
      ND_dom_set_aux w b hb (U 0 k) {A} (b A) (by simp) (by simpa using hU0 k)
    exact fun k => ⟨hu k, hDstep 0 hi hu k⟩
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hu : ∀ k, b (U (i + 1) k) = !b A := fun k =>
      ND_dom_set_aux w b hb (U (i + 1) k) {D i k} (b A) (by simp [(hprev k).2])
        (by simpa using hU i (by omega) k)
    exact fun k => ⟨hu k, hDstep (i + 1) hi hu k⟩

