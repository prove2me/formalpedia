-- Prove2me | solution 1 for ImaginaryBiluLinial.thm1_complex_rank1_psd_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T18:27:59.229062+00:00
-- url     : https://prove2.me/submissions/e3c84fba-f128-4d41-80a0-908eb5954ae3

import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg

theorem solution (s : Int) (hs : s = 1 ∨ s = -1) :
    let w0 : ZGauss := ⟨1, 0⟩
    let w1 : ZGauss := ⟨0, -s⟩
    ZGauss.mul w0 (ZGauss.conj w0) = ⟨1, 0⟩ ∧
    ZGauss.mul w1 (ZGauss.conj w1) = ⟨1, 0⟩ ∧
    ZGauss.mul w0 (ZGauss.conj w1) = ⟨0, s⟩ ∧
    ZGauss.mul w1 (ZGauss.conj w0) = ⟨0, -s⟩ := by
  rcases hs with rfl | rfl <;> decide
