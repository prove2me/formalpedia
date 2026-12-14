-- Prove2me | solution 1 for NashStackelberg.eq_4b
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:38.125344+00:00
-- url     : https://prove2.me/submissions/75591cfe-5697-4a17-84d0-d9c150bae49a

import Mathlib
import Definitions.hex_5a.hex_cb.Def_NashStackelberg_NASP_F
import Definitions.hex_34.hex_db.Def_NashStackelberg_NASP_cost

open Matrix NashStackelberg

theorem solution {n : ℕ} (N : NASP n) (i : Fin n) (x : (j : Fin n) → N.Var j → ℝ)
    (h : ∀ x' ∈ N.F i, N.cost i x ≤ N.cost i (Function.update x i x')) :
    ∀ x' ∈ convexHull ℝ (N.F i), N.cost i x ≤ N.cost i (Function.update x i x') := by
  let d : N.Var i → ℝ := N.c i + ∑ j ∈ Finset.univ.erase i, N.C i j *ᵥ x j
  have hcost (y : N.Var i → ℝ) : N.cost i (Function.update x i y) = d ⬝ᵥ y := by
    have hsum : (∑ j ∈ Finset.univ.erase i, N.C i j *ᵥ Function.update x i y j) =
        ∑ j ∈ Finset.univ.erase i, N.C i j *ᵥ x j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [NASP.cost, Function.update_self, hsum, ← add_dotProduct]
  have hlin : IsLinearMap ℝ (fun y => d ⬝ᵥ y) :=
    ⟨fun u v => dotProduct_add d u v, fun a v => dotProduct_smul a d v⟩
  intro y hy
  rw [hcost]
  refine convexHull_min ?_ (convex_halfSpace_ge hlin (N.cost i x)) hy
  intro z hz
  exact (h z hz).trans_eq (hcost z)
