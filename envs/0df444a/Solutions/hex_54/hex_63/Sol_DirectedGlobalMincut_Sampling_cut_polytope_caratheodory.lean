-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.cut_polytope_caratheodory
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:57:23.073134+00:00
-- url     : https://prove2.me/submissions/f55dd70c-4fd7-45fa-8692-afea45ac05d5

import Mathlib
import Theorems.hex_bc.hex_3e.Thm_DirectedGlobalMincut_Sampling_cut_polytope_integral

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (R : Fin k → Finset (Fin m)), k ≤ m + 1 ∧ (∀ i, 0 < c i) ∧
      ∑ i, c i = 1 ∧
      (∀ i, (∀ e, 0 ≤ incidence (R i) e) ∧ ∑ e, incidence (R i) e = (n : ℝ) - 1 ∧
        ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + incidence (R i) e) S) ∧
      ∀ e, h e = ∑ i, c i * incidence (R i) e := by
  have H := cut_polytope_integral G r T hT
  dsimp only at H
  have hmem := (Set.ext_iff.1 H.1 h).1 ⟨h0, htot, hcut⟩
  obtain ⟨ι, _, z, w, hz, hai, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hcard : Fintype.card ι ≤ m + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ m := by
      calc _ ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
        _ = m := Module.finrank_fin_fun ℝ
    omega
  have hzX := fun i => hz (Set.mem_range_self i)
  have hex : ∀ i, ∃ R : Finset (Fin m), z i = incidence R := fun i => (hzX i).2
  choose R hR using hex
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => w (eqv.symm j), fun j => R (eqv.symm j), hcard,
    fun j => hw0 _, ?_, fun j => ?_, fun e => ?_⟩
  · rw [← hw1]; exact Equiv.sum_comp eqv.symm w
  · have := (hzX (eqv.symm j)).1
    rw [hR] at this
    exact this
  · have := congrFun hsum e
    rw [← this, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hR]
    exact (Equiv.sum_comp eqv.symm (fun i => w i * incidence (R i) e)).symm
