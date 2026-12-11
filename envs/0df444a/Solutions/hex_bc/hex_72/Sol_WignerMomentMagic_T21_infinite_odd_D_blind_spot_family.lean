-- Prove2me | solution 1 for WignerMomentMagic.T21_infinite_odd_D_blind_spot_family
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:29.430189+00:00
-- url     : https://prove2.me/submissions/f6148626-344a-4742-8fae-f4cd730f4b94

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Mathlib.Tactic

open WignerMomentMagic


theorem solution (D : Nat) (hD : 3 ≤ D) :
    (43 * D + 21) * (43 * D + 21) < (275 * D + 237) * (8 * D) ∧
    (43 * D + 21) * (43 * D + 21) * (43 * D + 21) < (2089 * D + 2007) * (64 * D * D) ∧
    0 < 81 * (D - 1) := by refine ⟨by nlinarith, by nlinarith [mul_pos (show 0 < D by omega) (show 0 < D by omega)], by omega⟩
