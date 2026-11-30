-- Prove2me | solution 1 for BookProof.QgOuterFockFlow.comparison_dom_dense
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-02T03:08:45.727026+00:00
-- url     : https://prove2.me/submissions/90faad23-7a83-4646-9120-c5346aa5cc6e

import Mathlib
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_2c.hex_26.Def_ChapterNavierStokesCanonicalVector
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_4f.hex_6d.Def_ChapterA4

set_option autoImplicit false

open BookProof.NavierStokesFlow.CanonicalVector
open BookProof.QgOuterFockFL
open Filter Topology
open BookProof.FarisLavine BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.StoneBridge BookProof.ChapterStoneResolvent BookProof.EsaClosure
open BookProof.ChapterSirkTrotterKato

noncomputable section

open BookProof.NavierStokesFlow.CanonicalVector BookProof.QgOuterFockFL BookProof.FarisLavine BookProof.QgOuterFockCoreFL BookProof.StoneBridge BookProof.ChapterStoneResolvent BookProof.EsaClosure BookProof.ChapterSirkTrotterKato in
theorem solution {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (C : Comparison F) : Dense ((C.dom : Submodule ℂ F) : Set F) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, hx⟩ := C.surj y
  have h0 : (inner ℂ (x : F) y : ℂ) = 0 := Submodule.inner_right_of_mem_orthogonal x.2 hy
  have hpos := C.pos x
  have hre : quadForm C.op x + ‖(x : F)‖ ^ 2 = 0 := by
    have := congrArg Complex.re h0
    rw [← hx, inner_add_right, Complex.add_re, inner_self_eq_norm_sq_to_K] at this
    unfold quadForm
    simpa [← Complex.ofReal_pow] using this
  have hn : ‖(x : F)‖ = 0 := by nlinarith [norm_nonneg (x : F)]
  have hx0 : x = 0 := by
    ext; simpa using hn
  rw [← hx, hx0]; simp

end
