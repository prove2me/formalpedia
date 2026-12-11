-- Prove2me | solution 1 for WignerMomentMagic.T22_signed_monotone_shift_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:28.260197+00:00
-- url     : https://prove2.me/submissions/4c075784-bd01-4b79-a80b-91b74861fa24

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Mathlib.Tactic

open WignerMomentMagic


theorem solution (D P b N u : Int)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (huP : u ≤ P) (huN : u ≤ N)
    (hCS : (P - u) * (P - u) ≤ (D + N) * (b + u)) :
    (P - N) * (P - N) ≤ (D + N) * (b + N) := by nlinarith [mul_nonneg (show (0:Int) ≤ N - u by omega) (show (0:Int) ≤ D + 2*P - u by omega)]
