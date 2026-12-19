-- Prove2me | solution 1 for GrothendieckLB.Supplement.cq_initial_hermite_center_moment_4
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:46:27.508715+00:00
-- url     : https://prove2.me/submissions/694b9fa0-8f06-4b1d-ab2f-f417aa277234

import Theorems.hex_0f.hex_e1.Thm_GrothendieckLB_Supplement_cq_initial_hermite_transform_moment_4

open GrothendieckLB.Supplement

theorem solution :
    ∀ n < 377, let x := (CQHeadCertificate.first (2*n)).e4
      let y := (CQHeadArithmetic.sumCombinations (fun j => CQHeadArithmetic.scaleCombination
        (CQHeadCertificate.hc (2*n) j) (CQHeadCertificate.raw j)) (2*n+1)).e4
      x.lo+x.hi=y.lo+y.hi := by
  intro n hn
  have he := cq_initial_hermite_transform_moment_4 n hn
  exact congrArg (fun x : CQHeadArithmetic.Interval => x.lo + x.hi) he
