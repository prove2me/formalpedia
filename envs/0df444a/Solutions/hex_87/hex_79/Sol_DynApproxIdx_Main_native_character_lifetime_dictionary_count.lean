-- Prove2me | solution 1 for DynApproxIdx.Main.native_character_lifetime_dictionary_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T00:11:45.616911+00:00
-- url     : https://prove2.me/submissions/4d9e9c32-5840-40b1-991b-776f13022d49

import Definitions.hex_86.hex_b7.Def_DynApproxIdx_Main_NativeCharacterLifetimeDictionaryCount
import Theorems.hex_9a.hex_ed.Thm_DynApproxIdx_Main_native_bounded_lifetime_dictionary_count

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeCharacterLifetimeDictionaryCount
open DynApproxIdx.Main.NativeBoundedLifetimeDictionaryCount
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NumericParsePass

theorem solution : NativeCharacterLifetimeDictionaryCount.Spec := by
  intro s n t rows hn hvalid hstep hrows
  have h := native_bounded_lifetime_dictionary_count n 2 t rows hvalid hstep hrows
  omega
