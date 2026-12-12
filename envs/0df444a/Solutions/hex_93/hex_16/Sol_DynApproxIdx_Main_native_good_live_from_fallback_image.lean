-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_live_from_fallback_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T02:25:03.899255+00:00
-- url     : https://prove2.me/submissions/22820b3e-201d-4fe4-b9f6-bc453504f909

import Definitions.hex_a2.hex_4e.Def_DynApproxIdx_Main_NativeGoodLiveFromFallbackImage
import Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame

open DynApproxIdx.Main
open RangeTree.RAM OrderedNameTable
open FixedScaleController (header)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger NativeFallbackImage NativeRejectedLive NativeGoodEditIngress
open NativeGoodLiveFromFallbackImage
open NativeEnterRejectedMode (width descriptor)

theorem solution : NativeGoodLiveFromFallbackImage.Spec := by
  intro w sc M X E N C n T m s fb flag agree
  rcases fb with ⟨U, inv, B, top, t, L, old, live, count, nonempty, names,
    radixBound, lengthBound, reserve, cells, growthBound, editBound, queryBound⟩
  have invFloor : 69*U+22 ≤ inv := by
    simpa [descriptor, NativeEnterRejectedMode.descriptor] using live.scale.2.1
  have topInv : top ≤ inv := by
    have topWidth : top ≤ width U := by omega
    dsimp [width, NativeEnterRejectedMode.width] at topWidth
    omega
  let d := s.put flagCell 1
  have frame : ∀ j, 128 ≤ j → j < inv+U → j ≠ header+2 →
      d.mem j = (fun j => (m j).toNat) j := by
    intro j lower upper counter
    have same := agree j lower counter
    simpa [d, NatState.put, flagCell, NativeRejectedHardQuery.flagCell, header] using same
  have live' := native_rejected_live_frame (cap sc) U inv B top t L old T
    ⟨fun j => (m j).toNat, [], []⟩ d live topInv frame
  refine ⟨U, inv, B, top, t, L, old, ?_⟩
  exact ⟨flag, live'⟩

