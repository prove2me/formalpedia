-- Prove2me | solution 3 for PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.continuous_gram
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:40:18.134387+00:00
-- url     : https://prove2.me/submissions/2f78861e-165d-4fb0-a9c2-676317687792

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
theorem solution (ε : Fin m → Bool) (i j : Fin n) :
    Continuous (fun x : Fin m → Fin n → ℂ => gramX ε x i j) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold gramX; first | fun_prop | continuity | measurability | simp_all | aesop)
