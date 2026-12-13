-- Prove2me | solution 1 for DynApproxIdx.Main.native_restricted_lifetime_dictionary_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T00:03:13.397766+00:00
-- url     : https://prove2.me/submissions/7fd1e1a2-2c62-418b-9430-2e76ee4a4dea

import Definitions.hex_4a.hex_aa.Def_DynApproxIdx_Main_NativeRestrictedLifetimeDictionaryCount
import Theorems.hex_9a.hex_ed.Thm_DynApproxIdx_Main_native_bounded_lifetime_dictionary_count

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeRestrictedLifetimeDictionaryCount
open DynApproxIdx.Main.NativeBoundedLifetimeDictionaryCount
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NumericParsePass

theorem solution : NativeRestrictedLifetimeDictionaryCount.Spec := by
  intro s n t rows hn hvalid hstep hrows
  have h := native_bounded_lifetime_dictionary_count n 6 t rows hvalid hstep hrows
  omega
