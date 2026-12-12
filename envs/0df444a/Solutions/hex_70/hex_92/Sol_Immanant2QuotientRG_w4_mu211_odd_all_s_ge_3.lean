-- Prove2me | solution 1 for Immanant2QuotientRG.w4_mu211_odd_all_s_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:16:52.823841+00:00
-- url     : https://prove2.me/submissions/494348a5-b67b-403f-8e69-10b6294bb56a

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
import Theorems.hex_c7.hex_a9.Thm_Immanant2QuotientRG_evalPoly_pos_of_pos_head
import Theorems.hex_c5.hex_b0.Thm_Immanant2QuotientRG_evalPoly_shift

open Immanant2QuotientRG

theorem solution (t : Nat) :
    let s : Int := 3 + (t : Int)
    0 < s - 2 ∧ 0 < s - 1 ∧ 0 < 2 * s - 1 ∧ 0 < 2 * s + 3 ∧
    0 < evalPoly k_odd_w4 s := by
  dsimp only
  have hshift : polyShift k_odd_w4 3 = k_odd_w4_shifted := by decide
  have hpos : 0 < evalPoly k_odd_w4 (3 + (t : Int)) := by
    rw [← evalPoly_shift, hshift]
    exact evalPoly_pos_of_pos_head 1725940000
      [3228026800, 2633324000, 1227632568, 361918490, 71076155,
       9623213, 917494, 65000, 5687, 893, 96, 4]
      (by decide) (by decide) t
  exact ⟨by omega, by omega, by omega, by omega, hpos⟩
