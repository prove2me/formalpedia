-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_compiler_buffer_preserved
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T01:32:25.075652+00:00
-- url     : https://prove2.me/submissions/2b876d79-de48-4b0c-8a0b-79675464d8ef

import Definitions.hex_dc.hex_45.Def_DynApproxIdx_Main_NativeGoodCompilerBufferPreserved
import Theorems.hex_83.hex_6c.Thm_DynApproxIdx_Main_native_good_compiler_buffer_frame
import Theorems.hex_6a.hex_37.Thm_DynApproxIdx_Main_native_good_compiler_buffer_scratch_layout

open DynApproxIdx.Main

theorem solution : NativeGoodCompilerBufferPreserved.Spec := by
  intro mode a D j H top words U q row x old done s d width rs
    henough hlimit hjobs htop hgap hrow hq hout hwords
  have hframe := native_good_compiler_buffer_scratch_layout a D j top words U q width rs
    henough hlimit hjobs htop hgap hrow hq
  exact native_good_compiler_buffer_frame mode a j H D top words row x old done s d q width rs
    hout hframe hwords
