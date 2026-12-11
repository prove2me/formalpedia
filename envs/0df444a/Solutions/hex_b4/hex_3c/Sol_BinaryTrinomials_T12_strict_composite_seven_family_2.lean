-- Prove2me | solution 2 for BinaryTrinomials.T12_strict_composite_seven_family
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:13:21.067396+00:00
-- url     : https://prove2.me/submissions/38bd8d87-910f-420f-a010-5e3637e10b85

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_5d.hex_a1.Thm_BinaryTrinomials_T09_seven_divides_M_3t_plus_1
import Theorems.hex_a1.hex_a8.Thm_BinaryTrinomials_pow4_mono_le

open BinaryTrinomials

theorem solution (t : Nat) (ht : 1 ≤ t) :
    7 < M_mod (3 * t + 1) ∧ M_mod (3 * t + 1) % 7 = 0 := by
  refine ⟨?_, T09_seven_divides_M_3t_plus_1 t⟩
  have hle : 4 ≤ 3 * t + 1 := by omega
  have hp := pow4_mono_le 4 (3 * t + 1) hle
  have h4 : pow4 4 = 256 := rfl
  unfold M_mod
  omega
