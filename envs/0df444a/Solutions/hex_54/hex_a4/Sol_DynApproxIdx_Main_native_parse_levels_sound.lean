-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_sound
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T15:42:24.653885+00:00
-- url     : https://prove2.me/submissions/85c976a7-4815-40d8-82d7-c66aa367d9f0

import Definitions.hex_6a.hex_b4.Def_DynApproxIdx_Main_NativeParseLevelsSound
import Theorems.hex_c7.hex_f0.Thm_DynApproxIdx_Main_native_edit_layer_result_sound

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsSound
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.MeasuredSequence (Sound)

theorem solution : NativeParseLevelsSound.Spec := by
  intro H xs j p hFamily hj hOriginal
  have hOld : Sound orderOps p.current.original := by
    rw [hOriginal]
    exact hFamily j hj
  have hNew := native_edit_layer_result_sound p hOld
  intro l hl
  by_cases hlj : l = j
  · subst l
    simpa [Function.update_self] using hNew
  · rw [Function.update_of_ne hlj]
    exact hFamily l hl
