-- Prove2me | solution 1 for Auto.aux_prod_filter_gt
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T14:23:11.963551+00:00
-- url     : https://prove2.me/submissions/b65d1933-050b-4e0b-85a1-5642738c1242

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

set_option autoImplicit false

theorem solution {k : ℕ} (f : Fin k → ℝ) (g : ℕ → ℝ)
    (hg : ∀ m (hm : m < k), g m = f ⟨m, hm⟩) (i : Fin k) :
    (∏ m ∈ Finset.univ.filter (fun m => i < m), f m) =
      ∏ m ∈ Finset.Ico (i.1 + 1) k, g m := by
  classical
  apply Finset.prod_bij (fun (m : Fin k) _ => m.1)
  · intro m hm
    exact Finset.mem_Ico.mpr ⟨Nat.succ_le_iff.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hm).2), m.2⟩
  · intro m₁ hm₁ m₂ hm₂ h
    exact Fin.ext h
  · intro m hm
    let q : Fin k := ⟨m, (Finset.mem_Ico.mp hm).2⟩
    refine ⟨q, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, Fin.lt_def.mpr (Nat.lt_of_succ_le (Finset.mem_Ico.mp hm).1)⟩
  · intro m hm
    exact (hg m.1 m.2).symm
