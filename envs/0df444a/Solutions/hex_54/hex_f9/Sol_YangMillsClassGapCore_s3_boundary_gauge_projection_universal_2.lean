-- Prove2me | solution 2 for YangMillsClassGapCore.s3_boundary_gauge_projection_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:15:24.707264+00:00
-- url     : https://prove2.me/submissions/82561132-7ffd-4443-ad5c-37adb4ddd5bb

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_63.hex_2e.Thm_YangMillsClassGapCore_s3_orbital_character_product
import Theorems.hex_31.hex_3e.Thm_YangMillsClassGapCore_sumS3_add
import Theorems.hex_84.hex_6f.Thm_YangMillsClassGapCore_sumS3_const_mul

open YangMillsClassGapCore

theorem solution (t : Nat) (g h : S3) :
    sumS3 (fun x => s3Kernel t (annularWord s3Group g h x))
      = 6 * s3ClassTransfer t g h := by
  have hcyc : ∀ (i : S3Irrep) (x : S3),
      s3Chi i (annularWord s3Group g h x)
      = s3Chi i (s3Mul (s3Mul (s3Mul x (s3Inv h)) (s3Inv x)) g) := by
    intro i x
    cases i <;> cases g <;> cases h <;> cases x <;> rfl
  have hinv : ∀ (i : S3Irrep), s3Chi i (s3Inv h) = s3Chi i h := by
    intro i; cases i <;> cases h <;> rfl
  have ho0 := s3_orbital_character_product .triv (s3Inv h) g
  have ho1 := s3_orbital_character_product .sgn (s3Inv h) g
  have ho2 := s3_orbital_character_product .std (s3Inv h) g
  simp only [s3Dim, Int.one_mul, hinv] at ho0 ho1
  simp only [s3Dim, hinv] at ho2
  unfold s3Kernel s3ClassTransfer
  rw [sumS3_add, sumS3_add, sumS3_const_mul, sumS3_const_mul, sumS3_const_mul]
  have hs0 : sumS3 (fun x => s3Chi .triv (annularWord s3Group g h x))
      = 6 * s3Chi .triv h * s3Chi .triv g := by
    have hfun : (fun x => s3Chi .triv (annularWord s3Group g h x))
        = (fun x => s3Chi .triv (s3Mul (s3Mul (s3Mul x (s3Inv h)) (s3Inv x)) g)) :=
      funext (hcyc .triv)
    rw [hfun]; exact ho0
  have hs1 : sumS3 (fun x => s3Chi .sgn (annularWord s3Group g h x))
      = 6 * s3Chi .sgn h * s3Chi .sgn g := by
    have hfun : (fun x => s3Chi .sgn (annularWord s3Group g h x))
        = (fun x => s3Chi .sgn (s3Mul (s3Mul (s3Mul x (s3Inv h)) (s3Inv x)) g)) :=
      funext (hcyc .sgn)
    rw [hfun]; exact ho1
  have hs2 : 2 * sumS3 (fun x => s3Chi .std (annularWord s3Group g h x))
      = 6 * s3Chi .std h * s3Chi .std g := by
    have hfun : (fun x => s3Chi .std (annularWord s3Group g h x))
        = (fun x => s3Chi .std (s3Mul (s3Mul (s3Mul x (s3Inv h)) (s3Inv x)) g)) :=
      funext (hcyc .std)
    rw [hfun]; exact ho2
  rw [hs0, hs1]
  have hterm2 : 2 * (2 : Int) ^ t * sumS3 (fun x => s3Chi .std (annularWord s3Group g h x))
      = (2 : Int) ^ t * (2 * sumS3 (fun x => s3Chi .std (annularWord s3Group g h x))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [hterm2, hs2]
  simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
  rw [Int.mul_comm (s3Chi .triv h) (s3Chi .triv g),
      Int.mul_comm (s3Chi .sgn h) (s3Chi .sgn g),
      Int.mul_comm (s3Chi .std h) (s3Chi .std g)]
