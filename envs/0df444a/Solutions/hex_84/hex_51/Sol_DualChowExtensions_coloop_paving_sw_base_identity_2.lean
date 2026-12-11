-- Prove2me | solution 2 for DualChowExtensions.coloop_paving_sw_base_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:11:04.146637+00:00
-- url     : https://prove2.me/submissions/40680e86-70c6-4463-a949-bd15631053b4

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (Φj φj Φjp φjp : Int) :
    (Φjp - φjp) * Φj + (Φj - φj) * (Φj - φj - Φjp)
    = (Φj - φj) * (Φj - φj) + (φj * Φjp - Φj * φjp) := by
  simp only [Int.mul_sub, Int.sub_mul]
  have e1 : Φjp * Φj = Φj * Φjp := Int.mul_comm Φjp Φj
  have e2 : φjp * Φj = Φj * φjp := Int.mul_comm φjp Φj
  have e3 : φj * Φj = Φj * φj := Int.mul_comm φj Φj
  rw [e1, e2, e3]
  omega
