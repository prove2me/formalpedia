-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.packing_non_respecting_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:44:50.012139+00:00
-- url     : https://prove2.me/submissions/92048a3c-1842-4794-8bbb-09ffa917871d

import Mathlib
import Theorems.hex_5b.hex_ca.Thm_DirectedGlobalMincut_Sampling_arborescence_crosses

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (k : ℕ) (y : Fin k → ℝ) (U : Fin k → Finset (Fin m)) (hy : ∀ i, 0 ≤ y i)
    (hU : ∀ i, IsTree G r (U i)) (hpack : ∀ e, ∑ i, y i * incidence (U i) e ≤ w e)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    ∑ i, y i * (((U i ∩ G.enteringArcs S).card : ℝ) - 1) ≤ ∑ e ∈ G.enteringArcs S, w e - ∑ i, y i ∧
      ∑ i, y i * (if OneRespects G (U i) S then 0 else 1) ≤
        ∑ e ∈ G.enteringArcs S, w e - ∑ i, y i := by
  have hcard : ∀ i, ((U i ∩ G.enteringArcs S).card : ℝ) =
      ∑ e ∈ G.enteringArcs S, incidence (U i) e := by
    intro i
    simp only [incidence]
    rw [Finset.sum_boole]
    congr 2
    ext e; simp [and_comm]
  have hle : ∑ i, y i * ((U i ∩ G.enteringArcs S).card : ℝ) ≤ ∑ e ∈ G.enteringArcs S, w e := by
    calc ∑ i, y i * ((U i ∩ G.enteringArcs S).card : ℝ)
        = ∑ e ∈ G.enteringArcs S, ∑ i, y i * incidence (U i) e := by
          simp_rw [hcard, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ e ∈ G.enteringArcs S, w e := Finset.sum_le_sum (fun e _ => hpack e)
  have hge : ∀ i, 1 ≤ (U i ∩ G.enteringArcs S).card := fun i =>
    arborescence_crosses G r (U i) (hU i) S hS
  have h1 : ∑ i, y i * (((U i ∩ G.enteringArcs S).card : ℝ) - 1) ≤
      ∑ e ∈ G.enteringArcs S, w e - ∑ i, y i := by
    have : ∑ i, y i * (((U i ∩ G.enteringArcs S).card : ℝ) - 1) =
        ∑ i, y i * ((U i ∩ G.enteringArcs S).card : ℝ) - ∑ i, y i := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  refine ⟨h1, le_trans (Finset.sum_le_sum (fun i _ => ?_)) h1⟩
  apply mul_le_mul_of_nonneg_left _ (hy i)
  unfold OneRespects
  split_ifs with h
  · have : (1 : ℝ) ≤ ((U i ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast hge i
    linarith
  · have h2 : 2 ≤ (U i ∩ G.enteringArcs S).card := by have := hge i; omega
    have : (2 : ℝ) ≤ ((U i ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast h2
    linarith
