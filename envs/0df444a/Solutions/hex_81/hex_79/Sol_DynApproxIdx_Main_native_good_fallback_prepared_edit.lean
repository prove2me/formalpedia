-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_fallback_prepared_edit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T02:47:55.984853+00:00
-- url     : https://prove2.me/submissions/f3070ce5-13c3-4138-b345-45fb88d107ff

import Definitions.hex_ec.hex_d2.Def_DynApproxIdx_Main_NativeGoodFallbackPreparedEdit
import Theorems.hex_ec.hex_57.Thm_DynApproxIdx_Main_native_good_fallback_image_live
import Theorems.hex_fe.hex_e7.Thm_DynApproxIdx_Main_native_good_edit_start_prepared_with_pointer_install

open DynApproxIdx.Main
open NativeGoodFallbackPreparedEdit

theorem solution (sc M X E N C : ℕ) :
    NativeGoodFallbackPreparedEdit.Spec sc M X E N C := by
  intro w es ts coins c nonempty imageAt
  obtain ⟨U, inv, B, top, t, L, old, goodLive⟩ :=
    native_good_fallback_image_live sc M X E N C es ts coins c nonempty imageAt
  refine ⟨U, inv, B, top, t, L, old, goodLive, ?_⟩
  intro i e valid radixFit roomBound reserve sTag sPos sRaw
  exact native_good_edit_start_prepared_with_pointer_install
    (RangeTree.RAM.cap sc) U inv B top i t L old ts e
    (FixedScaleController.observe c) goodLive valid radixFit roomBound reserve sTag sPos sRaw
