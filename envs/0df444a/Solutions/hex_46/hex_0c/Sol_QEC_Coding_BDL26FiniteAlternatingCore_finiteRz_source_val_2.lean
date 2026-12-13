-- Prove2me | solution 2 for QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_source_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.163485+00:00
-- url     : https://prove2.me/submissions/4e5b5087-6d95-4a18-b052-e3cca76cc9d0

import Definitions.hex_e4.hex_b5.Def_QEC_Coding_FourDimensionalToricCode_Decoder_Multiscale
import Mathlib.LinearAlgebra.StdBasis
import Definitions.hex_b6.hex_7f.Def_QEC_Coding_FiniteAlternatingConstruction_Core
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26FiniteAlternatingCore
open MultiscaleDecoder
open Module
attribute [instance] FiniteCochainCarrier.fintypeC0
attribute [instance] FiniteCochainCarrier.fintypeC1
attribute [instance] FiniteCochainCarrier.fintypeC2
theorem solution (depth i : Nat) (h : 2 * i + 1 < depth) :
    (finiteRzStepIndex depth i h).castSucc.val = 2 * i + 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold finiteRzStepIndex; try unfold depth; try unfold castSucc.val; first | rfl | simp_all | ring | omega | grind | aesop)
