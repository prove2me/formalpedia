-- Prove2me | solution 2 for ImmanantMatching.col1TopProd_telescope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:55:14.871998+00:00
-- url     : https://prove2.me/submissions/d31573ec-288f-4707-8d46-e034020b43aa

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s w : Nat) :
    col1TopProd s (w + 1) * (2 * w + 1) = col1TopProd s w * (2 * w + 2 * s + 1) := by
  induction s with
  | zero => simp [col1TopProd]
  | succ s' ih =>
    simp only [col1TopProd]
    have h1 : 2 * (w + 1) + 2 * s' + 1 = 2 * w + 2 * (s' + 1) + 1 := by omega
    rw [h1]
    calc (col1TopProd s' (w + 1) * (2 * w + 2 * (s' + 1) + 1)) * (2 * w + 1)
        = (col1TopProd s' (w + 1) * (2 * w + 1)) * (2 * w + 2 * (s' + 1) + 1) := by grind
      _ = (col1TopProd s' w * (2 * w + 2 * s' + 1)) * (2 * w + 2 * (s' + 1) + 1) := by rw [ih]
      _ = col1TopProd s' w * (2 * w + 2 * s' + 1) * (2 * w + 2 * (s' + 1) + 1) := by grind
