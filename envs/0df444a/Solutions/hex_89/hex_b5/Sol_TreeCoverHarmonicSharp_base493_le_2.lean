-- Prove2me | solution 2 for TreeCoverHarmonicSharp.base493_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:10:36.142636+00:00
-- url     : https://prove2.me/submissions/3e6301ed-9da6-4f87-9921-ef5a207dc2c3

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9
import Theorems.hex_63.hex_6d.Thm_TreeCoverHarmonicSharp_LHalfFuel_depth_eq
import Theorems.hex_85.hex_10.Thm_TreeCoverHarmonicSharp_base500_ok

open TreeCoverHarmonicSharp

theorem solution (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 493) :
    LHalf k * LHalf k ≤ 25 * k := by
  have hEq : LHalf k = LHalfFuel 5 k := by
    unfold LHalf
    by_cases hk5 : 5 ≤ k
    · exact LHalfFuel_depth_eq 5 k k hk5 (by omega)
    · have h1 := LHalfFuel_depth_eq 0 k k (Nat.zero_le k) (by omega)
      have h2 := LHalfFuel_depth_eq 0 5 k (Nat.zero_le 5) (by omega)
      rw [h1, h2]
  rw [hEq]
  have h := base500_ok
  unfold checkBase500 at h
  rw [List.all_eq_true] at h
  have hhi : (k - 1) / 20 ∈ List.range 25 := by rw [List.mem_range]; omega
  have hinner := h ((k - 1) / 20) hhi
  rw [List.all_eq_true] at hinner
  have hlo : (k - 1) % 20 ∈ List.range 20 := by rw [List.mem_range]; omega
  have hres := hinner ((k - 1) % 20) hlo
  have hk_eq : 20 * ((k - 1) / 20) + (k - 1) % 20 + 1 = k := by omega
  simp only [hk_eq, decide_eq_true_eq] at hres
  exact hres
