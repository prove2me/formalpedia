-- Prove2me | solution 1 for OAI.QuantitativeVanDerWaerden.uniformTarget_lt_one_eighth
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T09:24:32.190783+00:00
-- url     : https://prove2.me/submissions/d62c45f1-1aff-472c-b41b-bdf19f101a80

import Definitions.hex_ab.hex_2b.Def_VSubmissionRecordFixedCoefficient2
set_option autoImplicit false
set_option maxHeartbeats 2000000

open OAI.QuantitativeVanDerWaerden in
theorem solution {c : ℝ} (hc : c < 1 / 8) : UniformTarget c := by
  obtain ⟨e, he, hu⟩ := exists_rat_btwn
    (show (0:ℝ) < min (1/1000000000000) ((1/8 - c)/2) from
      lt_min (by norm_num) (by linarith))
  obtain ⟨hs, hd⟩ := lt_min_iff.mp hu
  let cfg : FixedCoeff := ⟨e, Rat.cast_pos.mp he, by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa using hs⟩
  apply uniformTarget_mono _ uniformTarget_cofinal
  rw [fcCe]
  change c ≤ 1/8 - 2 * (e:ℝ)
  linarith
