-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fixed_scale_residual_long_route
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T19:39:58.116595+00:00
-- url     : https://prove2.me/submissions/d1eb8f04-89dc-4ad7-85ec-64f056538165

import Definitions.hex_e0.hex_03.Def_DynApproxIdx_Main_NativeBoundedFixedScaleResidualLongRoute
import Theorems.hex_01.hex_f5.Thm_DynApproxIdx_Main_native_bounded_fallback_long_route_at
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFixedScaleResidualLongRoute
open DynApproxIdx.Main.NativeBoundedFixedScaleResidualHandler (Code)
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAM
open DynApproxIdx.Main.NativeBoundedFallbackLongRouteCode (longPc)
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem solution : NativeBoundedFixedScaleResidualLongRoute.Spec := by
  intro R hard rejected commit next frame code
  have queryAt : At R rejected ((NativeBoundedFallbackQueryInput.program frame).emit.code rejected) := by
    have codeEq : (NativeBoundedFallbackQueryRAM.program frame).emit.code rejected =
        (NativeBoundedFallbackQueryInput.program frame).emit.code rejected ++
        NativeEmptyAnswerSkip.program.emit.code
          (rejected+(NativeBoundedFallbackQueryInput.program frame).emit.size) := by
      simp [NativeBoundedFallbackQueryRAM.program,Cmd.emit,Block.code]
    intro i hi
    have h := code.fallback i (by rw [codeEq]; simp; omega)
    rw [codeEq,List.getElem?_append_left hi] at h
    exact h
  exact native_bounded_fallback_long_route_at frame rejected R queryAt
