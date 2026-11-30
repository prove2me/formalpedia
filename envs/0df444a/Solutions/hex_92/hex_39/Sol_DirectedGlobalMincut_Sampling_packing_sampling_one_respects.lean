-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.packing_sampling_one_respects
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:16.532302+00:00
-- url     : https://prove2.me/submissions/36461d6c-a65d-4562-9455-17c7e8692ef8

import Mathlib
import Theorems.hex_5b.hex_ca.Thm_DirectedGlobalMincut_Sampling_arborescence_crosses

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (k : ℕ) (y : Fin k → ℝ) (U : Fin k → Finset (Fin m)) (hy : ∀ i, 0 ≤ y i)
    (hU : ∀ i, IsTree G r (U i)) (hpack : ∀ e, ∑ i, y i * incidence (U i) e ≤ w e)
    (hY : 0 < ∑ i, y i) (α : ℝ) (S : Finset (Fin n)) (hS : IsRootedCut r S)
    (hα : ∑ e ∈ G.enteringArcs S, w e ≤ α * ∑ i, y i) :
    2 - α ≤ ∑ i, y i / (∑ j, y j) * (if OneRespects G (U i) S then 1 else 0) := by
  set Y := ∑ j, y j with hYdef
  -- pointwise: indicator ≥ 2 - crossings
  have hpt : ∀ i, 2 - ((U i ∩ G.enteringArcs S).card : ℝ) ≤
      (if OneRespects G (U i) S then 1 else 0) := by
    intro i
    have h1 := arborescence_crosses G r (U i) (hU i) S hS
    unfold OneRespects
    split_ifs with h
    · rw [h]; norm_num
    · have : 2 ≤ (U i ∩ G.enteringArcs S).card := by omega
      have : (2 : ℝ) ≤ ((U i ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast this
      linarith
  -- crossings as a sum of incidences
  have hcard : ∀ i, ((U i ∩ G.enteringArcs S).card : ℝ) =
      ∑ e ∈ G.enteringArcs S, incidence (U i) e := by
    intro i
    unfold incidence
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  -- expected crossings ≤ α
  have hexp : ∑ i, y i / Y * ((U i ∩ G.enteringArcs S).card : ℝ) ≤ α := by
    have : ∑ i, y i / Y * ((U i ∩ G.enteringArcs S).card : ℝ) =
        (∑ e ∈ G.enteringArcs S, ∑ i, y i * incidence (U i) e) / Y := by
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcard i, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [this, div_le_iff₀ hY]
    calc (∑ e ∈ G.enteringArcs S, ∑ i, y i * incidence (U i) e)
        ≤ ∑ e ∈ G.enteringArcs S, w e := Finset.sum_le_sum (fun e _ => hpack e)
      _ ≤ α * Y := hα
  have hsum1 : ∑ i, y i / Y = 1 := by
    rw [← Finset.sum_div, div_self (ne_of_gt hY)]
  calc 2 - α ≤ ∑ i, y i / Y * (2 - ((U i ∩ G.enteringArcs S).card : ℝ)) := by
        have : ∑ i, y i / Y * (2 - ((U i ∩ G.enteringArcs S).card : ℝ)) =
            2 * ∑ i, y i / Y - ∑ i, y i / Y * ((U i ∩ G.enteringArcs S).card : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [this, hsum1]; linarith
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hpt i) (div_nonneg (hy i) hY.le)
