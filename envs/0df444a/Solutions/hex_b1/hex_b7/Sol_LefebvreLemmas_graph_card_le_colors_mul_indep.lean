-- Prove2me | solution 1 for LefebvreLemmas.graph_card_le_colors_mul_indep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:52:11.366736+00:00
-- url     : https://prove2.me/submissions/5c065448-b966-43b0-8d89-fe450056d786

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k a : ℕ} (C : G.Coloring (Fin k))
    (hα : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ a) :
    Fintype.card V ≤ k * a := by
  classical
  have hb (c : Fin k) : (Finset.univ.filter (fun v => C v = c)).card ≤ a := by
    apply hα
    intro u hu v hv _
    exact C.not_adj_of_mem_colorClass (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  simpa [Nat.mul_comm] using (Finset.card_le_mul_card_image_of_maps_to (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin k))) (f := fun v => C v) (fun _ _ => Finset.mem_univ _) a (fun c _ => hb c))
