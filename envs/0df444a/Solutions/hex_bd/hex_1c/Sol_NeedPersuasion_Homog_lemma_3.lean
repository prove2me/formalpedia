-- Prove2me | solution 1 for NeedPersuasion.Homog.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:10.319736+00:00
-- url     : https://prove2.me/submissions/1819a340-1cc9-4f25-943a-0596ea12a185

import Mathlib
import Definitions.hex_0d.hex_c7.Def_NeedPersuasion_Homog_Model

open NeedPersuasion.Homog

theorem solution (M : Model) (hM : M.Standing) (π : ℕ → ℝ) (hπ : π ∈ PiAP M)
    (q k : ℕ) (hqk : q < k) :
    M.lamH ^ (k - q) * π q ≤ π k ∧ π k ≤ M.lam ^ (k - q) * π q := by
  have hH : 0 ≤ M.lamH := hM.2.1
  have hTotal : 0 ≤ M.lam := add_nonneg hM.1.le hH
  have bounds (d : ℕ) :
      M.lamH ^ d * π q ≤ π (q + d) ∧ π (q + d) ≤ M.lam ^ d * π q := by
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨lo, hi⟩ := hπ.2.2.1 (q + d)
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc M.lam]
      exact ⟨(mul_le_mul_of_nonneg_left ih.1 hH).trans lo,
        hi.trans (mul_le_mul_of_nonneg_left ih.2 hTotal)⟩
  simpa only [Nat.add_sub_of_le hqk.le] using bounds (k - q)
