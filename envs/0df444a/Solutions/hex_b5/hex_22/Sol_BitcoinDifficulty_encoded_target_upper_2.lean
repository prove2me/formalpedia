-- Prove2me | solution 2 for BitcoinDifficulty.encoded_target_upper
-- status  : ACCEPTED   (prove)
-- author  : @pitimespi
-- created : 2026-10-29T15:15:42.54208+00:00
-- url     : https://prove2.me/submissions/3d5ab678-1fdb-4f02-b72e-5eced18bdf1b

import Definitions.hex_13.hex_c2.Def_BitcoinDifficulty
import Theorems.hex_e5.hex_f9.Thm_BitcoinPow_clamp_bounds
import Theorems.hex_40.hex_f7.Thm_BitcoinPow_getCompact_le
import Theorems.hex_95.hex_95.Thm_BitcoinPow_nextWork_le_powLimit
import Theorems.hex_7b.hex_da.Thm_BitcoinPow_round_mono
import Theorems.hex_0a.hex_a3.Thm_BitcoinDifficulty_raw_target_bounds

open BitcoinDifficulty BitcoinPow

private theorem clamp_nat_bounds (actual : Int) :
    302400 ≤ (clampTimespan actual).toNat ∧ (clampTimespan actual).toNat ≤ 4838400 := by
  have h := BitcoinPow.clamp_bounds actual
  simp only [targetTimespan] at h
  omega

private theorem calculateNextWork_eq (bits : BitVec 32) (lastTime firstTime : Int) :
    calculateNextWork bits lastTime firstTime = getCompact (rawNextTarget (setCompact bits) lastTime firstTime) := rfl

private theorem raw_lt_width (t : Nat) (ht : t ≤ powLimit) (lastTime firstTime : Int) :
    rawNextTarget t lastTime firstTime < width := by
  have h := (BitcoinDifficulty.raw_target_bounds t ht lastTime firstTime).1
  simp only [powLimit, width] at ht ⊢
  omega

/-- **The encoded target at most quadruples per period**, whatever the timestamps. -/
theorem solution (bits : BitVec 32) (hb : BitcoinPow.setCompact bits ≤ BitcoinPow.powLimit)
    (lastTime firstTime : Int) :
    BitcoinPow.setCompact (BitcoinPow.calculateNextWork bits lastTime firstTime) ≤ 4 * BitcoinPow.setCompact bits := by
  rw [calculateNextWork_eq]
  have h1 := BitcoinPow.getCompact_le _ (raw_lt_width _ hb lastTime firstTime)
  have h2 := (BitcoinDifficulty.raw_target_bounds _ hb lastTime firstTime).1
  omega
