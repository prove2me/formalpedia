-- Prove2me | solution 1 for YoungMultichainReciprocity.choose_2m1_m_eq_m1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:45:57.397122+00:00
-- url     : https://prove2.me/submissions/ce26a86a-9943-48bc-aac6-a069534375b6

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_f3.hex_58.Thm_YoungMultichainReciprocity_choose_symm_step

open YoungMultichainReciprocity

theorem solution (m : Nat) (hm : 1 ≤ m) :
    choose (2 * m - 1) m = choose (2 * m - 1) (m - 1) := by
  have h := choose_symm_step (2 * m - 1) (m - 1) (by omega)
  have h1 : 2 * m - 1 - (m - 1) = m := by omega
  have h2 : (m - 1) + 1 = m := by omega
  rw [h1, h2] at h
  exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h).symm
