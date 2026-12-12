-- Prove2me | solution 1 for C89cBilinearRefinement.thm_F_diff_in_U
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:28:07.621517+00:00
-- url     : https://prove2.me/submissions/8bf40a76-a951-4ac6-a061-cc455769ed9b

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG
import Theorems.hex_21.hex_9f.Thm_C89cBilinearRefinement_allPairXor_false_eq_allEqual
import Theorems.hex_57.hex_c6.Thm_C89cBilinearRefinement_allPairXor_true_eq_allDiff
import Theorems.hex_16.hex_3a.Thm_C89cBilinearRefinement_allPairXor_xorPairs

open C89cBilinearRefinement

theorem solution (ps1 ps2 : List (Bool × Bool)) (x2 x1 y2 y1 : Bool)
    (hlen : ps1.length = ps2.length)
    (h1 : inF ps1 x2 x1 = true) (h2 : inF ps2 y2 y1 = true) :
    inU (xorPairs ps1 ps2) (xor x2 y2) = true := by
  have hx : allPairXor (!x2) ps1 = true := by
    simp only [inF, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with ⟨⟨hzm, heq⟩, _⟩ | ⟨⟨hzm, _⟩, hdif⟩
    · rw [hzm]; simp [allPairXor_false_eq_allEqual, heq]
    · rw [hzm]; simp [allPairXor_true_eq_allDiff, hdif]
  have hy : allPairXor (!y2) ps2 = true := by
    simp only [inF, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h2
    rcases h2 with ⟨⟨hzm, heq⟩, _⟩ | ⟨⟨hzm, _⟩, hdif⟩
    · rw [hzm]; simp [allPairXor_false_eq_allEqual, heq]
    · rw [hzm]; simp [allPairXor_true_eq_allDiff, hdif]
  have hxor : xor (!x2) (!y2) = xor x2 y2 := by cases x2 <;> cases y2 <;> rfl
  unfold inU
  rw [← hxor]
  exact allPairXor_xorPairs ps1 ps2 (!x2) (!y2) hlen hx hy
