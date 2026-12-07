-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecToC.jm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:08:58.909827+00:00
-- url     : https://prove2.me/submissions/b2c3d018-de9e-47fd-943c-410d8831ac5f

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B
namespace GlobalTheory.CompanionTheory.SecToC
theorem _root_.solution (N : ℕ) (h : M22) (t α β : ℂ) : 0 ≤ jm N h t α β := by
  unfold jm
  positivity
end GlobalTheory.CompanionTheory.SecToC
