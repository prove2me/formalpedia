-- Prove2me | solution 1 for MixedPB.seq_phragmen_load_update_adds_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:50:38.82549+00:00
-- url     : https://prove2.me/submissions/ebe5515a-564d-45df-af72-a73610b9687c

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ)
    (ht : ∑ i ∈ supporters I p, max 0 (t - ℓ i) = I.cost p) :
    ∑ i, (if i ∈ supporters I p then max (ℓ i) t else ℓ i) = ∑ i, ℓ i + I.cost p ∧
    (∀ i, ℓ i ≤ (if i ∈ supporters I p then max (ℓ i) t else ℓ i)) ∧
    (∀ i ∈ supporters I p, t ≤ (if i ∈ supporters I p then max (ℓ i) t else ℓ i)) := by
  refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
  · have hterm : ∀ i, (if i ∈ supporters I p then max (ℓ i) t else ℓ i)
        = ℓ i + (if i ∈ supporters I p then max 0 (t - ℓ i) else 0) := by
      intro i
      split_ifs
      · rcases le_total (ℓ i) t with h | h
        · rw [max_eq_right h, max_eq_right (by linarith)]; ring
        · rw [max_eq_left h, max_eq_left (by linarith)]; ring
      · ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ht]
  · split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · rw [if_pos hi]; exact le_max_right _ _
