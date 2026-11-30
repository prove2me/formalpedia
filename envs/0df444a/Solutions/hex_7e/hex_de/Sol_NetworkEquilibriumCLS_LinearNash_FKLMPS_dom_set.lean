-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FKLMPS.dom_set
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:55:07.08499+00:00
-- url     : https://prove2.me/submissions/af236cea-578b-45f1-a5cd-8802c002346e

import Theorems.hex_5d.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_dominated
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut

open Finset NetworkEquilibriumCLS.LinearNash

theorem solution {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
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

