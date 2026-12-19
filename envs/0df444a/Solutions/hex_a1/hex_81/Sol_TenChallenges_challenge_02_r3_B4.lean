-- Prove2me | solution 1 for TenChallenges.challenge_02_r3_B4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T15:40:18.571005+00:00
-- url     : https://prove2.me/submissions/28f36d45-a266-415f-bc59-f3369f4714b2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d3.hex_f5.Thm_TenChallenges_excl_minors_GF2
import Theorems.hex_3b.hex_c8.Thm_TenChallenges_excl_minors_GF3
import Definitions.hex_48.hex_6b.Def_TenChallenges_Challenge_02
set_option autoImplicit false
open TenChallenges

theorem solution : statement_02 3 4 := by
  have mono : ∀ (p m B B' : ℕ) [Fact p.Prime], B ≤ B' →
      ExcludedMinorsAtMost p m B → ExcludedMinorsAtMost p m B' := by
    intro p m B B' _ h ⟨S, hS, hM⟩
    exact ⟨S, hS.trans h, hM⟩
  intro p m hp hm hle
  have h2 : 2 ≤ p := hp.out.two_le
  have hm1 : m = 1 := by
    by_contra hcon
    have h2m : 2 ≤ m := by omega
    have : 2 ^ 2 ≤ p ^ m := (Nat.pow_le_pow_left h2 2).trans (Nat.pow_le_pow_right (by omega) h2m)
    omega
  subst hm1
  have hp3 : p ≤ 3 := by simpa using hle
  interval_cases p
  · exact mono 2 1 1 4 (by norm_num) (@excl_minors_GF2 hp)
  · exact @excl_minors_GF3 hp
