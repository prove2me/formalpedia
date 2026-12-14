-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.FcCut.mulC_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:31:25.053913+00:00
-- url     : https://prove2.me/submissions/b0a849c5-c9de-43bf-9983-407f959ec6b7

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_5e.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteCutoffBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ZeroAtInfty InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcCut
open PositivityTheory.RgBcC.Fc
theorem solution (a : ℝ → ℂ) (ha : Continuous a) (f : C₀(ℝ, ℂ)) (R : ℝ)
    (hf : ∀ y, R ≤ |y| → a y * f y = 0) (y : ℝ) : mulC a ha f R hf y = a y * f y := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold mulC; first | fun_prop | continuity | measurability | simp_all | aesop)
