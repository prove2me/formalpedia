-- Prove2me | solution 1 for SubstitutePricing.Mixed.value_step
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:18:08.534176+00:00
-- url     : https://prove2.me/submissions/c4b3abf4-46cc-41f3-bcc2-16cd268f3247

import Theorems.hex_47.hex_d3.Thm_SubstitutePricing_Mixed_proposition_2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Ring

set_option autoImplicit false
open SubstitutePricing.Mixed

theorem solution (M : Model) (hM : M.Assumptions) (t : ℕ) (ht : 1 ≤ t)
    (x : Fin M.n → ℕ) (m : ℝ) (hm : M.lhs15 t x m = M.rhs15 t x) :
    M.piM t x - M.piM (t - 1) x = M.lam * (m - M.μ)  := by
  classical
  have hex (s : ℕ) : ∃ z : ℝ, 1 ≤ s → M.lhs15 s x z = M.rhs15 s x := by
    by_cases hs : 1 ≤ s
    · obtain ⟨z, hz, _⟩ := (proposition_2 M hM s hs x).1
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  let ms : ℕ → ℝ := fun s => Classical.choose (hex s)
  have hms (s : ℕ) (hs : 1 ≤ s) : M.lhs15 s x (ms s) = M.rhs15 s x :=
    Classical.choose_spec (hex s) hs
  have hval (s : ℕ) (hs : 1 ≤ s) :
      M.piM s x = M.lam * ∑ j ∈ Finset.Icc 1 s, (ms j - M.μ) :=
    (proposition_2 M hM s hs x).2.2 ms
      (fun j hj => hms j (Finset.mem_Icc.mp hj).1)
  cases t with
  | zero => exact (Nat.not_succ_le_zero 0 ht).elim
  | succ k =>
    have hcur := hval (k + 1) ht
    have hprev : M.piM k x = M.lam * ∑ j ∈ Finset.Icc 1 k, (ms j - M.μ) := by
      cases k with
      | zero => simp [Model.piM]
      | succ j => exact hval (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
    have hlast : ms (k + 1) = m :=
      (proposition_2 M hM (k + 1) ht x).1.unique (hms (k + 1) ht) hm
    simp only [Nat.add_sub_cancel]
    rw [hcur, hprev, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), hlast]
    ring
