-- Prove2me | solution 1 for YM197.thm2_hook_content_m4_all_partitions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:57:08.225957+00:00
-- url     : https://prove2.me/submissions/662db930-0db4-4250-be62-01797bdbab31

import Theorems.hex_d6.hex_8e.Thm_YM197_mul_le_mul_z

open YM197

theorem solution (m0 : Nat) :
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 6) * (m0 + 7)) /\
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 6) * (m0 + 3)) /\
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 3) * (m0 + 4)) /\
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 3) * (m0 + 2)) := by
  have h12 : m0 + 1 <= m0 + 2 := Nat.le.step Nat.le.refl
  have h13 : m0 + 1 <= m0 + 3 := Nat.le.step h12
  have h14 : m0 + 1 <= m0 + 4 := Nat.le.step h13
  have h17 : m0 + 1 <= m0 + 7 := Nat.le.step (Nat.le.step (Nat.le.step h14))
  have h23 : m0 + 2 <= m0 + 3 := Nat.le.step Nat.le.refl
  have h26 : m0 + 2 <= m0 + 6 := Nat.le.step (Nat.le.step (Nat.le.step h23))
  have h35 : m0 + 3 <= m0 + 5 := Nat.le.step (Nat.le.step Nat.le.refl)
  have h44 : m0 + 4 <= m0 + 4 := Nat.le.refl
  exact And.intro
    (mul_le_mul_z (mul_le_mul_z (mul_le_mul_z h44 h35) h26) h17)
    (And.intro
      (mul_le_mul_z (mul_le_mul_z (mul_le_mul_z h44 h35) h26) h13)
      (And.intro
        (mul_le_mul_z (mul_le_mul_z (mul_le_mul_z h44 h35) h23) h14)
        (mul_le_mul_z (mul_le_mul_z (mul_le_mul_z h44 h35) h23) h12)))
