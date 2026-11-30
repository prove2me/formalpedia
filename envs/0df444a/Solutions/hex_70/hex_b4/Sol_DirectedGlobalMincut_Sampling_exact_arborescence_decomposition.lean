-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.exact_arborescence_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:12:55.93669+00:00
-- url     : https://prove2.me/submissions/0e6b6510-fdf4-49da-99ff-700364808156

import Mathlib
import Theorems.hex_5a.hex_6e.Thm_DirectedGlobalMincut_Sampling_edmonds_weighted_packing
import Theorems.hex_0d.hex_e3.Thm_DirectedGlobalMincut_Sampling_tree_card

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ)
    (hsum : ∑ e, w e = k * (n - 1))
    (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e) :
    ∃ A : Fin k → Finset (Fin m), (∀ s, IsTree G r (A s)) ∧
      ∀ e, (Finset.univ.filter (fun s => e ∈ A s)).card = w e := by
  obtain ⟨A, hA, hmult⟩ := edmonds_weighted_packing G r w k hcut
  refine ⟨A, hA, ?_⟩
  have hdc : ∑ e, (Finset.univ.filter (fun s => e ∈ A s)).card = ∑ s, (A s).card := by
    have h1 : ∀ e, (Finset.univ.filter (fun s => e ∈ A s)).card =
        ∑ s, if e ∈ A s then 1 else 0 := by
      intro e; rw [Finset.sum_boole, Nat.cast_id]
    have h2 : ∀ s, (A s).card = ∑ e, if e ∈ A s then 1 else 0 := by
      intro s; rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext e; simp
    simp_rw [h1, h2]; exact Finset.sum_comm
  have htot : ∑ e, (Finset.univ.filter (fun s => e ∈ A s)).card = ∑ e, w e := by
    rw [hdc, hsum]
    simp_rw [fun s => (tree_card G r (A s) (hA s)).1]
    simp
  intro e
  have := (Finset.sum_eq_sum_iff_of_le (fun e (_ : e ∈ Finset.univ) => hmult e)).1 htot
  exact this e (Finset.mem_univ e)
