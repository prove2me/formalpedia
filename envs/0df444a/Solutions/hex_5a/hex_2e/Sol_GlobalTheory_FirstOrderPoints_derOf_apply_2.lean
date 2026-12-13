-- Prove2me | solution 2 for GlobalTheory.FirstOrderPoints.derOf_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:54.212482+00:00
-- url     : https://prove2.me/submissions/9e03a75d-f78f-4062-9d05-ff12ace53f3e

import Mathlib
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroDeformationFactorsThroughLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FirstOrderPoints
open TrivSqZeroExt
variable {R₀ B K : Type} [CommRing R₀] [CommRing B] [Field K] [Algebra R₀ B]
  [Algebra B K] [Algebra R₀ K] [IsScalarTower R₀ B K]
theorem solution (h : B →+* DualNumber K) (hfst : ∀ b, (h b).fst = algebraMap B K b)
    (hc : ∀ a : R₀, (h (algebraMap R₀ B a)).snd = 0) (b : B) :
    derOf h hfst hc b = (h b).snd := by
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
  | (try unfold derOf; try unfold snd; first | rfl | simp_all | ring | omega | grind | aesop)
