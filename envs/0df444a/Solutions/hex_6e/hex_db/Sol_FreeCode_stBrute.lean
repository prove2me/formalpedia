-- Prove2me | solution 1 for FreeCode.stBrute
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:36:51.118358+00:00
-- url     : https://prove2.me/submissions/7f22343b-5c62-4414-a8fa-c6df062f04f2

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_81.Def_FreeCode_Defs
import Definitions.hex_9f.hex_4f.Def_FreeCode_Code
import Definitions.hex_74.hex_a1.Def_FreeCode_ReaderCert
import Definitions.hex_d8.hex_93.Def_FreeCode_Behind
import Definitions.hex_0d.hex_c8.Def_SplitSat_Leaf
import Definitions.hex_8d.hex_43.Def_SplitSat_Sizes
import Definitions.hex_6a.hex_36.Def_SplitSat_Simulate
import Definitions.hex_44.hex_04.Def_ToTuring_Poly_Range
import Definitions.hex_e0.hex_c6.Def_ToTuring_Poly_Basic
import Batteries.Data.Nat.Lemmas
import Mathlib.Tactic
import Definitions.hex_ed.hex_8d.Def_FreeCode_Brute
import Theorems.hex_57.hex_7d.Thm_FreeCode_bruteCore_polyTimeSteps
import Theorems.hex_e0.hex_fa.Thm_FreeCode_brute_behind
import Theorems.hex_a3.hex_ab.Thm_FreeCode_overhead_le
import Theorems.hex_f9.hex_5c.Thm_FreeCode_readFree_polyT
import Theorems.hex_6d.hex_77.Thm_FreeCode_reads_readFree
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_2b.hex_ea.Thm_SplitSat_exists_simulates
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open FreeCode
open Groundwork Groundwork.Prog Paper SplitSat
namespace FreeCode
theorem _root_.solution : StBrute := by
  have hp : PolyTimeSteps (Stepped.mapIn readFree bruteCore) := by
    obtain ⟨h⟩ := bruteCore_polyTimeSteps
    exact ⟨IsPolyT.mapIn readFree_polyT⟩
  obtain ⟨M, q, hfin, hs⟩ := exists_simulates _ hp
  refine ⟨readFree, M, q, readFree_polyT, reads_readFree, hfin, hp, fun k => ?_, hs, fun k => ?_⟩
  · refine ⟨2 * (2 ^ k * (2 * k + 1) + 3) + k + 16, fun n φ h3 => ?_⟩
    obtain ⟨b, r, hb⟩ := brute_behind reads_readFree k n φ h3
    exact ⟨2 * 2 ^ n, b, r, hb, Nat.mul_le_mul_right _ (by omega)⟩
  · obtain ⟨c, hc⟩ : ∃ c, c = 2 * (2 ^ k * (2 * k + 1) + 3) + k + 16 := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = (2 ^ k * (k + 1) + 2 + c) ^ q := ⟨_, rfl⟩
    refine ⟨3 * q * G + (k + 1 + c) * q, fun n φ h3 => ?_⟩
    obtain ⟨b, r, hb⟩ := brute_behind reads_readFree k n φ h3
    rw [← hc] at r
    obtain ⟨ev⟩ := hs _ b _ _ r
    refine ⟨b, hb, ⟨⟨ev.toEvalsTo, ev.steps_le_m.trans ?_⟩⟩⟩
    have hpow := overhead_le h3 c q
    rw [← hG] at hpow
    have e0 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e1 : 2 * 2 ^ n + 1 ≤ 3 * 2 ^ n := by omega
    have e2 : (n + 2) ^ ((k + 1 + c) * q) ≤ (n + 2) ^ (3 * q * G + (k + 1 + c) * q) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    calc q * (2 * 2 ^ n + 1) * ((SatFree.enc φ).length + c * (n + 2) ^ c + 1) ^ q
        ≤ q * (3 * 2 ^ n) * (G * (n + 2) ^ (3 * q * G + (k + 1 + c) * q)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ e1) (hpow.trans (Nat.mul_le_mul_left _ e2))
      _ = 3 * q * G * (n + 2) ^ (3 * q * G + (k + 1 + c) * q) * 2 ^ n := by ring
      _ ≤ (3 * q * G + (k + 1 + c) * q) * (n + 2) ^ (3 * q * G + (k + 1 + c) * q) * 2 ^ n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
end FreeCode
