-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.isolated_enters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:00:49.997672+00:00
-- url     : https://prove2.me/submissions/7b4ae25c-bc20-44e1-9615-36b3cb85eecd

import Mathlib

set_option autoImplicit false

theorem solution (M : Finset (ℤ × ℤ)) (Ai : Finset ℤ) (a b : ℤ) (hab : (a, b) ∈ M) (ha : a ∈ Ai)
    (hiso : ∀ x ∈ M, x.1 ∈ Ai → x.1 = a) :
    (M.filter (fun x => x.1 ∈ Ai)).Nonempty ∧ ∀ y ∈ M.filter (fun x => x.1 ∈ Ai), y.1 = a := by
  refine ⟨⟨(a, b), Finset.mem_filter.mpr ⟨hab, ha⟩⟩, fun y hy => ?_⟩
  have hy' := Finset.mem_filter.mp hy
  exact hiso y hy'.1 hy'.2
