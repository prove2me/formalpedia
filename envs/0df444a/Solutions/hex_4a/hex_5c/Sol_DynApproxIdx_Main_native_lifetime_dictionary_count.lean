-- Prove2me | solution 1 for DynApproxIdx.Main.native_lifetime_dictionary_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T23:51:26.164054+00:00
-- url     : https://prove2.me/submissions/607bc1a6-93b2-487b-a72c-7593b06e116b

import Definitions.hex_2f.hex_2a.Def_DynApproxIdx_Main_NativeLifetimeDictionaryCount
import Theorems.hex_9e.hex_d9.Thm_DynApproxIdx_Main_native_parse_pack_count_growth

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeLifetimeDictionaryCount
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NumericParsePass

theorem solution : NativeLifetimeDictionaryCount.Spec := by
  intro n
  induction n with
  | zero =>
      intro t rows _ _ _
      simp
  | succ n ih =>
      intro t rows hvalid hstep hrows
      have hprev := ih t rows
        (by intro i hi; exact hvalid i (by omega))
        (by intro i hi; exact hstep i (by omega))
        (by intro i hi; exact hrows i (by omega))
      have hpack := native_parse_pack_count_growth (t n) (rows n) (hvalid n (by omega))
      rw [hstep n (by omega)]
      have hrow := hrows n (by omega)
      change count (pack (t n) (rows n)).2 ≤ count (t 0) + (n+1)
      omega
