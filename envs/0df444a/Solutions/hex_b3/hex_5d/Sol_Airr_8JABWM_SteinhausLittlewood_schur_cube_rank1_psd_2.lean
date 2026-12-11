-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.schur_cube_rank1_psd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:16:47.613476+00:00
-- url     : https://prove2.me/submissions/428668f0-3584-4d92-8471-6668ab22a898

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM
import Theorems.hex_37.hex_05.Thm_Airr_8JABWM_SteinhausLittlewood_GInt_normSq_nonneg

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (a1 a2 x1 x2 : GInt) :
    let u1 := a1 * x1.conj * ⟨x1.normSq, 0⟩
    let u2 := a2 * x2.conj * ⟨x2.normSq, 0⟩
    let s := u1 + u2
    0 ≤ s.normSq :=
  GInt.normSq_nonneg _
