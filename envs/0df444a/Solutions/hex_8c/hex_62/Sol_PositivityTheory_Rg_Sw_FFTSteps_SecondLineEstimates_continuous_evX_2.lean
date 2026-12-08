-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.continuous_evX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:28:57.117604+00:00
-- url     : https://prove2.me/submissions/8208e1a3-f489-4cda-88c1-1b27617729a2

import Definitions.hex_c9.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineA
import Definitions.hex_5e.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
variable {m n : ℕ}
theorem solution (P : PX m n) : Continuous (fun x : Fin m → Fin n → ℂ => evX P x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold evX; first | fun_prop | continuity | measurability | simp_all | aesop)
