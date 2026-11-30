-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_polytope_caratheodory
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:30:46.515546+00:00
-- url     : https://prove2.me/submissions/6989efa0-745d-46ce-84b3-eb967b311331

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), k ≤ m + 1 ∧ (∀ i, 0 < c i) ∧
      ∑ i, c i = 1 ∧ (∀ i, IsTree G r (U i)) ∧ ∀ e, x e = ∑ i, c i * incidence (U i) e := by
  obtain ⟨ι, _, z, w, hz, hai, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ m + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ m := by
      calc _ ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
        _ = m := Module.finrank_fin_fun ℝ
    omega
  have hex : ∀ i, ∃ U : Finset (Fin m), IsTree G r U ∧ z i = incidence U :=
    fun i => hz (Set.mem_range_self i)
  choose U hU hzU using hex
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => w (eqv.symm j), fun j => U (eqv.symm j), hcard,
    fun j => hw0 _, ?_, fun j => hU _, fun e => ?_⟩
  · rw [← hw1]; exact Equiv.sum_comp eqv.symm w
  · have := congrFun hsum e
    rw [← this, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hzU]
    exact (Equiv.sum_comp eqv.symm (fun i => w i * incidence (U i) e)).symm
