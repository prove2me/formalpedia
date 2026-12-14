-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_ram_conditional_from_live
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T00:13:33.408082+00:00
-- url     : https://prove2.me/submissions/0776b789-120a-4c16-8a0e-a615b961ce83

import Definitions.hex_79.hex_01.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMConditionalFromLive
import Theorems.hex_07.hex_b5.Thm_DynApproxIdx_Main_native_bounded_fallback_input_from_live
import Theorems.hex_3f.hex_ae.Thm_DynApproxIdx_Main_native_bounded_fallback_query_ram_safe_from_live

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAMConditionalFromLive
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAMConditional
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafe
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch)
open DynApproxIdx.Main.FixedScaleDispatch (tag)
open DynApproxIdx.Main.FixedScaleController (directory)
open DynApproxIdx.Main.NativeApproximatePath (paths)
open DynApproxIdx.Main.NativeRejectedLive (Live)
open RangeTree.RAM SignatureArena OrderedNameTable

theorem solution : NativeBoundedFallbackQueryRAMConditionalFromLive.Spec := by
  intro R U inv B top k t L old T P tail κ s u live topInv lenK pRaw pLength kFit pathFit rootFit
    uIn u0 u4 u5 u6 heap
  have read := native_bounded_fallback_input_from_live R U inv B top k t L old T P tail κ s u
    live topInv (by omega) pRaw pLength kFit rootFit uIn u0 u4 u5 u6 heap
  refine ⟨read,?_⟩
  intro v args v16 v17 v37 v40 v48 v31 words frame short
  have safe := native_bounded_fallback_query_ram_safe_from_live R U inv B top k t L old T P tail κ s u
    live topInv lenK pRaw short kFit pathFit uIn u0 u4 u5 u6 heap
  exact safe.snapshot v args v16 v17 v37 v40 v48 v31 words frame
