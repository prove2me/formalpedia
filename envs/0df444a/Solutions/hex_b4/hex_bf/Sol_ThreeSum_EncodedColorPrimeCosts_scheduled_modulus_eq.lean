-- Prove2me | solution 1 for ThreeSum.EncodedColorPrimeCosts.scheduled_modulus_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:01:21.286974+00:00
-- url     : https://prove2.me/submissions/b805b10c-2837-4572-8d4d-f3da422f2952

import Definitions.hex_4c.hex_69.Def_Submission_ThreeSum_LightEncodedColorPrime
import Definitions.hex_b2.hex_97.Def_Submission_ThreeSum_EncodedColorPrimeCosts
import Theorems.hex_2c.hex_72.Thm_ThreeSum_BandScales_bandSize_pos


set_option autoImplicit false
open ThreeSum ThreeSum.EncodedColorPrimeCosts
open Light Scales BandScales CostLedger ArithmeticStageBounds
namespace ThreeSum.EncodedColorPrimeCosts
theorem _root_.solution (n : ℕ) (A B C : List ℤ)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) :
    LightEncodedColorPrime.moduli A B C (bandSize n) (bandSize_pos n) hsA hsB hsC (primeWindow n)
      (LightBandPrimeDepth.depth (radix n) (primeWindow n))=
      BandPrimeScales.modulus n A.length B.length C.length
        (fun j => A.getD j 0) (fun j => B.getD j 0) (fun j => C.getD j 0)
        (BandRawA.sortedRecords A B C (bandSize n) (bandSize_pos n) hsA hsB hsC) := rfl
end ThreeSum.EncodedColorPrimeCosts
