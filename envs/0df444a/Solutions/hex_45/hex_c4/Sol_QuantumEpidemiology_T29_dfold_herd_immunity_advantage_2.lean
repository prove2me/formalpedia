-- Prove2me | solution 2 for QuantumEpidemiology.T29_dfold_herd_immunity_advantage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:27:57.613867+00:00
-- url     : https://prove2.me/submissions/8789fea9-e444-4af2-9807-35d7d2636eec

import Theorems.hex_4a.hex_ba.Thm_QuantumEpidemiology_mul_pos_int

open QuantumEpidemiology

theorem solution (d s bs g : Int)
    (hd : 2 ≤ d) (hs : 0 < s) (hsup : g < bs) (_hg : 0 < g) :
    s * (bs - g) < d * s * (bs - g) := by
  have h1 : 0 < s * (bs - g) := mul_pos_int hs (by omega)
  have h2 : 0 < (d - 1) * (s * (bs - g)) := mul_pos_int (by omega) h1
  rw [Int.sub_mul, Int.one_mul, ← Int.mul_assoc] at h2
  omega
