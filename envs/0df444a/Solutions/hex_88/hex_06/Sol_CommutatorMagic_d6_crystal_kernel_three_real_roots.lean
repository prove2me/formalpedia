-- Prove2me | solution 1 for CommutatorMagic.d6_crystal_kernel_three_real_roots
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:40:30.741767+00:00
-- url     : https://prove2.me/submissions/2c8e3499-4fe0-4066-bea0-3a47de1158a7

import Mathlib.Tactic

theorem solution :
    let q : Int → Int := fun u => u * u * u - 90 * u * u + 150 * u - 8
    q 0 < 0 ∧ q 1 > 0 ∧ q 2 < 0 ∧ q 100 > 0 := by
  intro q; simp only [q]; norm_num
