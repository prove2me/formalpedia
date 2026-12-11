-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.schur_cube_rank1_psd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:15:15.515905+00:00
-- url     : https://prove2.me/submissions/2e727d7a-5427-4da8-b613-c0beeee0528e

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (a1 a2 x1 x2 : GInt) :
    let u1 := a1 * x1.conj * ⟨x1.normSq, 0⟩
    let u2 := a2 * x2.conj * ⟨x2.normSq, 0⟩
    let s := u1 + u2
    0 ≤ s.normSq := by
  intro u1 u2 s
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
