-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_compiler_buffer_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T01:15:49.103118+00:00
-- url     : https://prove2.me/submissions/9f554bf4-17ff-4424-8fd0-a6e42137871e

import Definitions.hex_e0.hex_17.Def_DynApproxIdx_Main_NativeGoodCompilerBufferFrame

open DynApproxIdx.Main

theorem solution : NativeGoodCompilerBufferFrame.Spec := by
  intro mode a j H D top words row x old done s d q width rs hout hframe hwords
  rcases hout with ⟨_, _, _, _, _, _, _, hmem⟩
  intro i hi
  obtain ⟨hbelow, hpass, htop, hrow, hrowNext, hchanged⟩ := hframe i hi
  have hsame := hmem (q+i) hbelow hpass htop hrow hrowNext hchanged
  exact hsame.trans (hwords i hi)
