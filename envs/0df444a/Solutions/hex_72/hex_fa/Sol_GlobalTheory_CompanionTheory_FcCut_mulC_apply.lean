-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcCut.mulC_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:28:36.232054+00:00
-- url     : https://prove2.me/submissions/7be23a8c-5615-4366-820e-216dba3fd753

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
namespace GlobalTheory.CompanionTheory.FcCut
theorem _root_.solution (a : ℝ → ℂ) (ha : Continuous a) (f : C₀(ℝ, ℂ)) (R : ℝ)
    (hf : ∀ y, R ≤ |y| → a y * f y = 0) (y : ℝ) : mulC a ha f R hf y = a y * f y := rfl
end GlobalTheory.CompanionTheory.FcCut
