-- Prove2me | solution 1 for DynApproxIdx.Main.native_first_raw_parse
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:56:38.607936+00:00
-- url     : https://prove2.me/submissions/ae18b41e-7937-4170-847d-81f73616465c

import Definitions.hex_62.hex_3c.Def_DynApproxIdx_Main_NativeFirstRawParse
import Theorems.hex_e7.hex_fc.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_init
import Theorems.hex_42.hex_91.Thm_DynApproxIdx_Main_native_raw_swap_parse_frame
import Theorems.hex_ec.hex_37.Thm_DynApproxIdx_Main_native_first_raw_round_trip

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFirstRawParse
open DynApproxIdx.Main.FixedScaleController
  (header directory levels rounds firstSource arenaSize observe headerAt)
open DynApproxIdx.Main.NativeFallbackWindowCapacity (Room initialTop)
open DynApproxIdx.Main.NativeParseLevelsInit (arenas rows)
open DynApproxIdx.Main.NativeRawHeaderSwap (base)

private theorem cubic (s : ℕ) (hs : 2 ≤ s) : 608160*s^3 < (s+5)^8 := by
  by_cases small : s = 2
  · subst s; decide
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ s by omega)
  ring_nf
  omega

private theorem geometry (b p s sc : ℕ) (hb : b ≤ 6) (hp : p ≤ 1) (hs : 2 ≤ s)
    (lower : s+2 ≤ sc) : Geometry b p s sc := by
  have logLo := Nat.clog_pos (b := 2) (by decide) hs
  have logHi : Nat.clog 2 s ≤ s :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have levelsHi : levels b s ≤ 132*s := by
    unfold levels rounds
    have bound := Nat.mul_le_mul (show b+16 ≤ 22 by omega) logHi
    omega
  have arenaHi : arenaSize b p s ≤ 3620*s^2 := by
    have one : 256+60*(b+16)*s ≤ 1448*s := by
      have bound := Nat.mul_le_mul_right s (show b+16 ≤ 22 by omega)
      linarith only [bound, hs]
    have two : (s+3)^p ≤ s+3 := by
      simpa using Nat.pow_le_pow_right (show 0 < s+3 by omega) hp
    refine (Nat.mul_le_mul one two).trans ?_
    linarith only [Nat.mul_le_mul_right s hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold levels rounds
    positivity
  · have one : 1 ≤ (s+3)^p := Nat.one_le_pow _ _ (by omega)
    have bound := Nat.le_mul_of_pos_right (256+60*(b+16)*s) one
    unfold firstSource directory arenaSize levels rounds
    linarith only [bound, Nat.mul_le_mul_left (b+16) logHi, Nat.zero_le ((b+16)*s)]
  · unfold initialTop
    omega
  · calc
      _ ≤ (168*s)*(3620*s^2) := Nat.mul_le_mul (by omega) arenaHi
      _ = 608160*s^3 := by ring
      _ < (s+5)^8 := cubic s hs
      _ ≤ cap sc := Nat.pow_le_pow_left (by omega) _

private theorem atEntry : NativeFirstRawParse.AtEntry := by
  intro w b p k s a entry upd hard pc space v u c image handoff after
  obtain ⟨_, _, coins, z, init, keep⟩ := image
  obtain ⟨⟨_, _, _, _, _, _, _, _, heap⟩, coin, _⟩ := handoff
  refine ⟨rfl, rfl, after.coins.trans (coin.trans coins), z, init, ?_⟩
  intro j lo ne
  exact (after.mem j (Or.inr lo) (by omega) (by omega)).trans
    ((heap j lo).trans (keep j lo ne))

private theorem widthRoom (sc w : ℕ) (wide : NativeFirstRawEditLink.Width sc w) : cap sc ≤ 2^w := by
  have enough : 8*Nat.clog 2 (sc+3) ≤ w :=
    (Nat.mul_le_mul_right _ (show 8 ≤ 8*(NativeFirstRawEditLink.command.degree+1) by omega)).trans wide
  calc
    cap sc ≤ (2^Nat.clog 2 (sc+3))^8 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = 2^(8*Nat.clog 2 (sc+3)) := by rw [←pow_mul, Nat.mul_comm]
    _ ≤ 2^w := Nat.pow_le_pow_right (by decide) enough

private theorem runParse : NativeFirstRawParse.Run := by
  intro w b p k s sc a M N X pc R η c ops decs names H U room pos letter geo wide x ready image
    modes atPc code
  obtain ⟨_, _, _, z, init, keep⟩ := image
  have hi : (71+H)*U < cap sc := geo.high
  have source : firstSource b s ≤ U := geo.source
  have sep : 67*U ≤ initialTop s := geo.separated
  have first : firstSource b s = base H + 32 := rfl
  have baseEq : base H = 160 + 5*H := rfl
  have size : 192 ≤ U := by omega
  have fit : 71*U + H < cap sc := by
    have h := Nat.le_mul_of_pos_right H (show 0 < U by omega)
    rw [add_mul] at hi
    omega
  have word : firstSource b s < 2^w := lt_of_lt_of_le (by omega) (widthRoom sc w wide)
  have scale : s < cap sc := by
    have : 2 ≤ s := room.scale
    have sq := Nat.le_self_pow (by decide : 2 ≠ 0) s
    have high := room.scratchEnd
    unfold NativeEnterRejectedMode.scratch NativeFallbackWindowCapacity.arena at high
    omega
  have saved (j : ℕ) (low : 128 ≤ j) (ne : j ≠ header+2) :
      (c.mem j).toNat = (observe z).mem j :=
    congrArg BitVec.toNat (keep j low ne)
  have ptr : (c.mem (header+4)).toNat = directory :=
    (saved _ (by decide) (by decide)).trans (init.2.2.1 4)
  have height : (c.mem (header+5)).toNat = H :=
    (saved _ (by decide) (by decide)).trans (init.2.2.1 5)
  obtain ⟨t, cost, endPc, input, output, frame, raw, early, peak⟩ :=
    native_first_raw_round_trip w b k s sc a M N X pc R η c room pos letter scale wide geo.positive
      word (by omega) x ready ptr height atPc code
  let d := run R η c t
  have old (j : ℕ) (lo : 128 ≤ j) (below : j < initialTop s)
      (gap : j < base H ∨ base H+15 ≤ j) :
      (observe d).mem j = (observe z).mem j := by
    change (d.mem j).toNat = _
    rw [show d.mem j = c.mem j from frame j lo below gap]
    by_cases count : j = header+2
    · subst j
      have zero : (observe z).mem (header+2) = 0 := init.2.2.1 2
      exact ready.counter.trans zero.symm
    exact saved j lo count
  have initial := native_parse_levels_no_letter_init b p k s _ (observe z) (cap sc) U (67*U)
    ops decs names init (fun _ => rfl) modes (by omega) (by omega) (by omega)
    (by omega) (by omega) source hi
  refine ⟨t, cost, endPc, input, output, ?_, ?_, ?_, raw, early, peak⟩
  · intro j
    have := j.2
    exact (old _ (by unfold header; omega) (by unfold header; omega)
      (.inl (by unfold header; omega))).trans (init.2.2.1 j)
  · refine native_raw_swap_parse_frame.1 ops (arenas (cap sc) U (67*U) U H)
      directory H (firstSource b s) (firstSource b s) U (rows U) (fun _ => none)
      (fun _ => ∅) decs names _ _ initial (by simp [DirectoryParseRepair.highReady]) ?_
      (by intros; omega) ?_
    · intro j lo below
      change j < base H at below
      exact old j (by unfold directory at lo; omega) (by omega) (.inl below)
    · intro l hl q hq i hi
      apply old
      all_goals
        unfold NativeParseLevels.arenaAt MeasuredSpliceCompanion.base at *
        cases mode : NativeParseInfo.kind (ops l) <;> simp only [mode, arenas] at hq ⊢ <;> omega
  · intro j low below
    have free : j ≥ directory+5*H := by unfold directory; omega
    have beyond : base H+15 ≤ j := by omega
    exact (frame j (by omega) below (.inr beyond)).trans (ready.free j free)

theorem solution : NativeFirstRawParse.Spec := ⟨geometry, atEntry, runParse⟩
