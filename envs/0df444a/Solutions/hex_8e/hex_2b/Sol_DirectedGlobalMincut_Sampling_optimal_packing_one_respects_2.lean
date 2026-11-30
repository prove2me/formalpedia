-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.optimal_packing_one_respects
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:58.936135+00:00
-- url     : https://prove2.me/submissions/779a4c9a-4d0e-4c6b-b6a0-5ce42a4eba5f

import Mathlib
import Theorems.hex_5b.hex_ca.Thm_DirectedGlobalMincut_Sampling_arborescence_crosses

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (k : ℕ) (y : Fin k → ℝ) (U : Fin k → Finset (Fin m)) (hy : ∀ i, 0 ≤ y i)
    (hU : ∀ i, IsTree G r (U i)) (hpack : ∀ e, ∑ i, y i * incidence (U i) e ≤ w e)
    (S : Finset (Fin n)) (hS : IsRootedCut r S)
    (hopt : ∑ e ∈ G.enteringArcs S, w e ≤ ∑ i, y i) :
    ∀ i, 0 < y i → OneRespects G (U i) S := by
  have hcard : ∀ i, ((U i ∩ G.enteringArcs S).card : ℝ) =
      ∑ e ∈ G.enteringArcs S, incidence (U i) e := by
    intro i
    simp only [incidence]
    rw [Finset.sum_boole]
    congr 2
    ext e; simp [and_comm]
  have hle : ∑ i, y i * ((U i ∩ G.enteringArcs S).card : ℝ) ≤ ∑ i, y i := by
    calc ∑ i, y i * ((U i ∩ G.enteringArcs S).card : ℝ)
        = ∑ e ∈ G.enteringArcs S, ∑ i, y i * incidence (U i) e := by
          simp_rw [hcard, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ e ∈ G.enteringArcs S, w e := Finset.sum_le_sum (fun e _ => hpack e)
      _ ≤ ∑ i, y i := hopt
  have hge : ∀ i, (1 : ℝ) ≤ ((U i ∩ G.enteringArcs S).card : ℝ) := fun i => by
    exact_mod_cast arborescence_crosses G r (U i) (hU i) S hS
  have hzero : ∑ i, y i * (((U i ∩ G.enteringArcs S).card : ℝ) - 1) = 0 := by
    have hnn : 0 ≤ ∑ i, y i * (((U i ∩ G.enteringArcs S).card : ℝ) - 1) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hy i) (by linarith [hge i]))
    have : ∑ i, y i * (((U i ∩ G.enteringArcs S).card : ℝ) - 1) =
        ∑ i, y i * ((U i ∩ G.enteringArcs S).card : ℝ) - ∑ i, y i := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  intro i hi
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hy j)
    (by linarith [hge j]))).1 hzero i (Finset.mem_univ i)
  have h1 : ((U i ∩ G.enteringArcs S).card : ℝ) - 1 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact h
  unfold OneRespects
  have : ((U i ∩ G.enteringArcs S).card : ℝ) = 1 := by linarith
  exact_mod_cast this
