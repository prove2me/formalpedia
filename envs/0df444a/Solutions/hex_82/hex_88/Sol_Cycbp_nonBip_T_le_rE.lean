-- Prove2me | solution 1 for Cycbp.nonBip_T_le_rE
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:09:23.671241+00:00
-- url     : https://prove2.me/submissions/18b51ada-dd6a-4587-b79b-0b3d1079fac5

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Mathlib.Data.Nat.Log

open Cycbp

theorem solution {k n T : ℕ} (hk : 4 ≤ k) (hT : 2 ≤ T) (hn : (k - 1) ^ T ≤ n) :
    T ≤ rE n k := by
  have hb : 1 < k - 1 := by omega
  have hpow2 : (k - 1) ^ 2 ≤ (k - 1) ^ T :=
    Nat.pow_le_pow_right (by omega) hT
  have hn2 : (k - 1) ^ 2 ≤ n := hpow2.trans hn
  have h5 : 5 * k ≤ n + k ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    have e1 : (m + 4 - 1) ^ 2 = m ^ 2 + 6 * m + 9 := by
      rw [show m + 4 - 1 = m + 3 by omega]; ring
    have e2 : (m + 4) ^ 2 = m ^ 2 + 8 * m + 16 := by ring
    rw [e1] at hn2
    rw [e2]
    omega
  have hle : (k - 1) ^ T ≤ 2 * n + k ^ 2 - 5 * k := by omega
  unfold rE
  calc T = Nat.clog (k - 1) ((k - 1) ^ T) := (Nat.clog_pow (k - 1) T hb).symm
    _ ≤ Nat.clog (k - 1) (2 * n + k ^ 2 - 5 * k) := Nat.clog_mono_right _ hle
