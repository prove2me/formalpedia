-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_compiler_input_no_letter
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T21:58:08.074473+00:00
-- url     : https://prove2.me/submissions/829f64a2-19f9-4eb1-9055-890cad13d922

import Definitions.hex_c2.hex_e2.Def_DynApproxIdx_Main_NativeParseLevelsCompilerInputNoLetter
import Theorems.hex_0c.hex_20.Thm_DynApproxIdx_Main_native_parse_levels_compiler_input

open DynApproxIdx.Main
open FixedScaleController DirectoryParseRepair NativeCompiledParseEdit NativeParseLevels
open NativeParseLevelsNoLetter NativeParseLevelsCompilerInput NativeParseLevelsCompilerInputNoLetter
open OrderedNameTable NativeMeasuredSplice MeasuredSequence NativeCompanionReplay

theorem solution : NativeParseLevelsCompilerInputNoLetter.Spec := by
  intro ops arenas D H top U rows xs dones decs names s j op a row x q bitBase i n width side rs old
    himage hj hop ha hrow hx hold hcontrol hhigh hjobs hbit hphysical
  have hsource : ∀e∈flatten x,labelAllowed e.1 := by
    intro e he
    rw [hx] at he
    exact himage.2 j hj e he
  exact native_parse_levels_compiler_input ops arenas D H top U rows xs dones decs names s
    j op a row x q bitBase i n width side rs old himage.1 hj hop ha hrow hx hold
    hcontrol hhigh hjobs hbit (hphysical.toCompiled hsource)
