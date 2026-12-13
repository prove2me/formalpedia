-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_pack_count_growth
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T22:46:33.038648+00:00
-- url     : https://prove2.me/submissions/e39b53b9-90d4-448e-ba6f-0895fa5b26c4

import Definitions.hex_6a.hex_44.Def_DynApproxIdx_Main_NativeParsePackCountGrowth
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning

open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NumericParsePass
open DynApproxIdx.Main

theorem solution : DynApproxIdx.Main.NativeParsePackCountGrowth.Spec := by
  intro t xs ht
  induction xs generalizing t with
  | nil => simp [pack]
  | cons x xs ih =>
      cases x with
      | keep id =>
          have h := ih t ht
          change count (pack t xs).2 ≤ count t + xs.length + 1
          omega
      | make key =>
          obtain ⟨hvalid, _, _, _, hcount, _⟩ := ordered_signature_name_interning t key ht
          have h := ih (intern t key).2 hvalid
          change count (pack (intern t key).2 xs).2 ≤ count t + xs.length + 1
          omega
