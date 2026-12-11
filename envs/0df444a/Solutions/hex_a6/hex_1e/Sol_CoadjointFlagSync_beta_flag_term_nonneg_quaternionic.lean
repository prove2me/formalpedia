-- Prove2me | solution 1 for CoadjointFlagSync.beta_flag_term_nonneg_quaternionic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:49:26.233789+00:00
-- url     : https://prove2.me/submissions/25e0d08e-bea8-47b2-b038-bc05fb31961b

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (dr ds u v w : Int)
    (hdr : 0 ≤ dr) (hds : 0 ≤ ds) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ dr * ds * (4 * 4 * (u * v) + 4 * (4 - 2) * w) := by
  have h1 : 0 ≤ dr * ds := Int.mul_nonneg hdr hds
  have h2 : 0 ≤ u * v := Int.mul_nonneg hu hv
  have h3 : 0 ≤ 4 * 4 * (u * v) + 4 * (4 - 2) * w := by omega
  exact Int.mul_nonneg h1 h3
