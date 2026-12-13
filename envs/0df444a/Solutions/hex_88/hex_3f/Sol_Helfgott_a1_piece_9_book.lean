-- Prove2me | solution 1 for Helfgott.a1_piece_9_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T05:45:17.821011+00:00
-- url     : https://prove2.me/submissions/016a4d0d-782c-4c8f-9d7a-b9f95f711a88
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
open TernaryGoldbach.MinorArcs
open Real

theorem solution {L : ℝ} (haL : (34 : ℝ) ≤ L) (hLb : L ≤ 41) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  exact TernaryGoldbach.MinorArcs.a1_piece_9 haL hLb
