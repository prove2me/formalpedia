-- Prove2me | solution 1 for ImaginaryBiluLinial.thm7_nonvacuous_skew_doubling_in_quotient_ring
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T18:34:56.02608+00:00
-- url     : https://prove2.me/submissions/38d0d169-9f27-4339-a39f-152dde7b19e5

import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg

theorem solution (m : Int) :
    let S : SkewAlg := ⟨0, 1⟩
    let SpI : SkewAlg := ⟨1, 1⟩
    let SmI : SkewAlg := ⟨-1, 1⟩
    let negS : SkewAlg := SkewAlg.neg S
    (SkewAlg.transp S = negS) ∧
    (SkewAlg.transp SpI = SkewAlg.neg SmI) ∧
    (SkewAlg.mul m S S = ⟨-(m - 1), 0⟩) ∧
    (SkewAlg.add (SkewAlg.mul m S S) (SkewAlg.mul m SpI SmI) = ⟨-(2 * m - 1), 0⟩) ∧
    (SkewAlg.add (SkewAlg.mul m S SpI) (SkewAlg.mul m SpI negS) = ⟨0, 0⟩) ∧
    (SkewAlg.add (SkewAlg.mul m SmI S) (SkewAlg.mul m negS SmI) = ⟨0, 0⟩) ∧
    (SkewAlg.add (SkewAlg.mul m SmI SpI) (SkewAlg.mul m negS negS) = ⟨-(2 * m - 1), 0⟩) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold SkewAlg.mul; simp
  · unfold SkewAlg.add SkewAlg.mul; simp; omega
  · unfold SkewAlg.add SkewAlg.mul SkewAlg.neg; simp; omega
  · unfold SkewAlg.add SkewAlg.mul SkewAlg.neg; simp; omega
  · unfold SkewAlg.add SkewAlg.mul SkewAlg.neg; simp; omega
