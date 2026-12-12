-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_text_raw_patch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:34:21.791106+00:00
-- url     : https://prove2.me/submissions/99b0a62d-9513-4fd7-81d8-13e90b9e2064

import Definitions.hex_b4.hex_b6.Def_DynApproxIdx_Main_NativeGoodTextRawPatch

open DynApproxIdx.Main.NativeGoodTextRawPatch
open DynApproxIdx.Main.NativeGoodTextImage
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.OrderedNameTable

theorem solution : DynApproxIdx.Main.NativeGoodTextRawPatch.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image hH
    R B top wb bo bn row rb i t L e s u d words L' prepared
  rcases image with ⟨_, parseTop, rows, xs, dones, decs, names, parsed, _, represented⟩
  refine ⟨parseTop, rows, xs, dones, decs, names, parsed, ?_, prepared.entered.edit⟩
  simpa [levelText] using represented 0 hH
