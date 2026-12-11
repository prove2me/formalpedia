-- Prove2me | solution 1 for BarnardSteinerbergerSharp.master_barnard_steinerberger_algebraic_backbone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:54:49.577134+00:00
-- url     : https://prove2.me/submissions/f97c7dae-6976-49f7-bae4-2d50ed8543ac

import Theorems.hex_59.hex_25.Thm_BarnardSteinerbergerSharp_certified_a_star_gt_half
import Theorems.hex_eb.hex_3f.Thm_BarnardSteinerbergerSharp_parabola_exceeds_four_fifths
import Theorems.hex_1d.hex_0b.Thm_BarnardSteinerbergerSharp_record_beats_madrid_ramos_0p87
import Theorems.hex_1b.hex_6a.Thm_BarnardSteinerbergerSharp_regime_I_excluded
import Theorems.hex_ea.hex_d8.Thm_BarnardSteinerbergerSharp_twentyfive_over_32_lt_five_sixths

open BarnardSteinerbergerSharp

theorem solution :
    (16 : Int) * 10240 < 6627 * 25 ∧
    (25 : Int) * 6 < 5 * 32 ∧
    (1 : Int) * 25 < 16 * 2 ∧
    (8055898520 : Int) * 100 < 87 * 10000000000 ∧
    (1 : Int) * 10000 < 2 * 5471 := by
  exact ⟨parabola_exceeds_four_fifths, twentyfive_over_32_lt_five_sixths,
         regime_I_excluded, record_beats_madrid_ramos_0p87, certified_a_star_gt_half.1⟩
