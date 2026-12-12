-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm66_chain_termination_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:04:36.818713+00:00
-- url     : https://prove2.me/submissions/fc932ade-02e7-4eaf-b850-1b2bf46eb677

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q
theorem solution :
    (∀ r S D d : Int, 2 ≤ r → 0 < D → 3 * d ≤ D → r * D < (r + 1) * S → 2 * d < S) ∧
    (∀ D yn : Int, D ≤ 6 * yn → 3 * yn ≤ D → D * D ≤ 9 * yn * (D - 2 * yn)) := by
  refine ⟨?_, ?_⟩
  · intro r S D d hr hD hd h
    apply Classical.byContradiction
    intro hc
    have h1 := Int.mul_le_mul_of_nonneg_left (show S ≤ 2 * d by omega) (show (0:Int) ≤ r + 1 by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left hd (show (0:Int) ≤ r + 1 by omega)
    have h3 := Int.mul_le_mul_of_nonneg_right hr (show (0:Int) ≤ D by omega)
    grind
  · intro D yn h1 h2
    have h := Int.mul_nonneg (show 0 ≤ D - 3 * yn by omega) (show 0 ≤ 6 * yn - D by omega)
    grind
