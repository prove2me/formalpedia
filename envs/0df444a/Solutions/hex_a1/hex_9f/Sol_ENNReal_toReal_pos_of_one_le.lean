-- Prove2me | solution 1 for ENNReal.toReal_pos_of_one_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:26:39.615343+00:00
-- url     : https://prove2.me/submissions/4a9b2d21-b17e-4b34-8ac3-b14cc3ff4d0b

import Theorems.hex_bc.hex_35.Thm_ENNReal_one_le_toReal
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

theorem solution {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≠ ⊤) : 0 < p.toReal :=
    LT.lt.trans_le (by simp) (one_le_toReal hp1 hp2)
