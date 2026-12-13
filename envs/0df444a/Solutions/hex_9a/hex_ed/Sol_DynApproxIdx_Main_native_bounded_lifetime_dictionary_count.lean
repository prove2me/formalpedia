-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_lifetime_dictionary_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T23:56:06.713041+00:00
-- url     : https://prove2.me/submissions/d19171bc-b06b-4195-aaca-71e27e36b960

import Definitions.hex_d7.hex_21.Def_DynApproxIdx_Main_NativeBoundedLifetimeDictionaryCount
import Theorems.hex_9e.hex_d9.Thm_DynApproxIdx_Main_native_parse_pack_count_growth

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedLifetimeDictionaryCount
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NumericParsePass

theorem solution : NativeBoundedLifetimeDictionaryCount.Spec := by
  intro n
  induction n with
  | zero =>
      intro q t rows _ _ _
      simp
  | succ n ih =>
      intro q t rows hvalid hstep hrows
      have hprev := ih q t rows
        (by intro i hi; exact hvalid i (by omega))
        (by intro i hi; exact hstep i (by omega))
        (by intro i hi; exact hrows i (by omega))
      have hpack := native_parse_pack_count_growth (t n) (rows n) (hvalid n (by omega))
      rw [hstep n (by omega)]
      have hrow := hrows n (by omega)
      change count (pack (t n) (rows n)).2 ≤ count (t 0) + (n+1)*q
      rw [Nat.succ_mul]
      omega
