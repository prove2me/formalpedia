-- Prove2me | solution 1 for LogRankCore.sub_sqrt_exact_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:11:43.246844+00:00
-- url     : https://prove2.me/submissions/50b0b351-02a1-4878-aba8-9a51b9847f52

import Definitions.hex_ed.hex_ff.Def_LogRankCore_95WSCZ

open LogRankCore

theorem solution (m Q delta : Nat) (hm : 2 ≤ m) (hd : 1 ≤ delta) (hQ : 2 * delta < Q) :
    m ^ (Q - delta) * m ^ delta = m ^ Q ∧ m ^ (Q - delta) < m ^ Q := by
  have hadd : (Q - delta) + delta = Q := by omega
  have heq : m ^ (Q - delta) * m ^ delta = m ^ Q := by
    rw [← Nat.pow_add, hadd]
  have hpos1 : 1 ≤ m ^ (Q - delta) := Nat.one_le_pow _ _ (by omega)
  have hge2 : 2 ≤ m ^ delta := by
    have h1 : m ^ 1 ≤ m ^ delta := Nat.pow_le_pow_right (by omega) hd
    rw [Nat.pow_one] at h1
    omega
  refine ⟨heq, ?_⟩
  have hmul : m ^ (Q - delta) * 1 < m ^ (Q - delta) * m ^ delta :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [Nat.mul_one, heq] at hmul
  exact hmul
