-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_live_long_physical
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T19:12:20.28066+00:00
-- url     : https://prove2.me/submissions/b246987e-e064-4c0b-8e9b-1c6f9420e9e5

import Definitions.hex_95.hex_04.Def_DynApproxIdx_Main_NativeBoundedFallbackLiveLongPhysical
import Theorems.hex_07.hex_b5.Thm_DynApproxIdx_Main_native_bounded_fallback_input_from_live
import Theorems.hex_a8.hex_f2.Thm_DynApproxIdx_Main_native_streaming_long_fallback_physical
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackLiveLongPhysical
open DynApproxIdx.Main.NativeRejectedLive (Live)
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (cutoff)
open DynApproxIdx.Main.NativeStreamingLongFallbackPhysical (program)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.RangeTree.RAM SignatureArena OrderedNameTable DynBrooks
set_option maxHeartbeats 1500000

theorem solution : NativeBoundedFallbackLiveLongPhysical.Spec := by
  intro σ bits U inv B top k t L old T P tail κ s u live topInv lenK letters pLen kFit rootFit
    uIn u0 u4 u5 u6 heap long wide R η pc c pcEq code start
  have inp : NativeBoundedFallbackQueryInput.Input (cap σ) base (pattern U inv)
      (snapshot U inv) (scratch U inv) (s.mem FixedScaleController.directory) inv k T.length κ P tail u :=
    native_bounded_fallback_input_from_live (cap σ) U inv B top k t L old T P tail κ s u
      live topInv lenK letters pLen kFit rootFit uIn u0 u4 u5 u6 heap
  have h := native_streaming_long_fallback_physical
  exact h (σ:=σ) (w:=bits) (frame:=base) (a:=pattern U inv) (b:=snapshot U inv)
    (tmp:=scratch U inv) (root:=s.mem FixedScaleController.directory) (inv:=inv)
    (k:=k) (n:=T.length) (P:=P) (T:=T) (tail:=tail) (κ:=κ) (s:=u) inp rfl long wide R η pc c pcEq code start
