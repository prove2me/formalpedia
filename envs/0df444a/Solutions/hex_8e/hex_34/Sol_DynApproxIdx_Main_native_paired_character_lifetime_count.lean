-- Prove2me | solution 1 for DynApproxIdx.Main.native_paired_character_lifetime_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T00:19:42.634521+00:00
-- url     : https://prove2.me/submissions/e59c93ed-54ff-4221-9a93-4cd3ce8d6742

import Definitions.hex_93.hex_65.Def_DynApproxIdx_Main_NativePairedCharacterLifetimeCount
import Theorems.hex_d9.hex_14.Thm_DynApproxIdx_Main_native_paired_lifetime_dictionary_count

open DynApproxIdx.Main
open DynApproxIdx.Main.NativePairedCharacterLifetimeCount
open DynApproxIdx.Main.NativePairedLifetimeDictionaryCount
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NumericParsePass

theorem solution : NativePairedCharacterLifetimeCount.Spec := by
  intro s n t oldRows newRows hn hvalid hmid hstep hrows
  have h := native_paired_lifetime_dictionary_count n t oldRows newRows hvalid hmid hstep hrows
  omega
