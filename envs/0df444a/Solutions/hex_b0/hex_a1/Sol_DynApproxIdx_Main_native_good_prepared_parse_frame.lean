-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_parse_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T13:45:20.874504+00:00
-- url     : https://prove2.me/submissions/b61cbdd6-a0ca-44bb-bdb1-d82b2b01b1ee

import Definitions.hex_98.hex_50.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrame
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

open DynApproxIdx.Main
open NativeGoodPreparedParseFrame NativeParseLevelsNoLetter
open NativeStartEditDirectory NativeLetterIngress NativeMeasuredSplice
open NativeParseLevels (arenaAt)
open MeasuredSpliceCompanion (base)
open RangeTree.RAM

theorem solution : NativeGoodPreparedParseFrame.Spec := by
  intro ops arenas D H parseTop U rows xs dones decs names imageState ingressState finalState
    high R B top wb bo bn row rb i t L e T words L' image prepared safe
  have dirFrame : ∀ c, D ≤ c → c < parseTop → finalState.mem c = imageState.mem c := by
    intro c hD htop
    rcases safe c (Or.inl ⟨hD, htop⟩) with
      ⟨h128, h136, h137, h138, hwb, hrb, htop', hmid, hrow, hwrite⟩
    have hfinal := prepared.frame c hwrite
    have hingress := prepared.entered.heap c h128 h136 h137 h138 hwb hrb htop' hmid hrow
    exact hfinal.trans hingress
  have arenaFrame : ∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      finalState.mem (base (arenaAt ops arenas l).C q+k) =
        imageState.mem (base (arenaAt ops arenas l).C q+k) := by
    intro l hl q hq k hk
    rcases safe (base (arenaAt ops arenas l).C q+k)
      (Or.inr ⟨l, hl, q, hq, k, hk, rfl⟩)
      with ⟨h128, h136, h137, h138, hwb, hrb, htop, hmid, hrow, hwrite⟩
    have hfinal := prepared.frame (base (arenaAt ops arenas l).C q+k) hwrite
    have hingress := prepared.entered.heap (base (arenaAt ops arenas l).C q+k)
      h128 h136 h137 h138 hwb hrb htop hmid hrow
    exact hfinal.trans hingress
  exact native_parse_levels_no_letter_frame ops arenas D H parseTop U rows xs dones decs names
    imageState finalState image high dirFrame arenaFrame
