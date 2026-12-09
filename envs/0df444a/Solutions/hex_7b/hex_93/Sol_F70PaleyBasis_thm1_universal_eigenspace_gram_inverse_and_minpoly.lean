-- Prove2me | solution 1 for F70PaleyBasis.thm1_universal_eigenspace_gram_inverse_and_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:30:57.831525+00:00
-- url     : https://prove2.me/submissions/2faf0fe3-db65-4c77-a4c6-9c07e0fe4613

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV
import Theorems.hex_50.hex_a6.Thm_F70PaleyBasis_bm_inv_core

open F70PaleyBasis

theorem solution (t : Int) :
    let q : Int := 2 * t + 1
    let m : Int := 2 * t * (t + 1)
    let G : BM := ⟨q, -1, 2⟩
    let Ginv : BM := ⟨q, q, -2⟩
    bmMul q m G Ginv = bmI (q * q) ∧
    bmMul q m (bmMul q m (bmSub G (bmI 1)) (bmSub G (bmI q))) (bmSub G (bmI (q * q))) = ⟨0, 0, 0⟩ := by
  intro q m G Ginv
  have h2m : 2 * m = q * q - 1 := by
    simp only [m, q, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have h4 : 2 * (2 * t * t) = 2 * t * (2 * t) := by
      rw [Int.mul_comm (2 * t) t, ← Int.mul_assoc]
    omega
  exact bm_inv_core q m h2m
