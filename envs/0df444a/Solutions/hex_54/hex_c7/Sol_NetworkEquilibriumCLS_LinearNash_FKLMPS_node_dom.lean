-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FKLMPS.node_dom
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:55:07.092638+00:00
-- url     : https://prove2.me/submissions/25822aa4-955b-45ed-9cdf-d8c1a5be5b3f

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


theorem solution (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (q : Fin G.n) (N S : Finset (Fin G.n)) (d : Bool)
    (hN : ∀ r, symW G.edgeW q r = if r ∈ N then G.wt q * G.wt r else 0)
    (hSN : S ⊆ N) (hS : ∀ r ∈ S, b r = d) (hq : 0 < G.wt q)
    (hdom : ∑ r ∈ N \ S, G.wt r < ∑ r ∈ S, G.wt r) : b q = !d := by
  apply ND_dom_set_aux G.edgeW b hb q S d hS
  have e1 : ∑ r ∈ Sᶜ, symW G.edgeW q r = G.wt q * ∑ r ∈ N \ S, G.wt r := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Sᶜ (· ∈ N)]
    rw [Finset.sum_eq_zero (s := Sᶜ.filter (fun r => r ∉ N)) (by
      intro r hr; simp at hr; rw [hN r, if_neg hr.2]), add_zero]
    have : Sᶜ.filter (· ∈ N) = N \ S := by ext r; simp [and_comm]
    rw [this]; exact Finset.sum_congr rfl fun r hr => by
      rw [hN r, if_pos (Finset.mem_sdiff.1 hr).1]
  have e2 : ∑ r ∈ S, symW G.edgeW q r = G.wt q * ∑ r ∈ S, G.wt r := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr => by rw [hN r, if_pos (hSN hr)]
  rw [e1, e2]; exact Nat.mul_lt_mul_of_pos_left hdom hq

