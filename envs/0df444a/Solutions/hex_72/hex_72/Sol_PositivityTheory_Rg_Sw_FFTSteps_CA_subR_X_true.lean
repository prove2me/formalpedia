-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.subR_X_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:34:39.564758+00:00
-- url     : https://prove2.me/submissions/9f917040-d8e2-4215-a780-1c9ed3f9eb3a

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA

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
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (u : Matrix (Fin m) (Fin m) ℂ) (a : Fin m) (i : Fin n) :
    subR u (X (a, i, true)) = ∑ b, C (star (u a b)) * X (b, i, true) := by
  simp [subR]
end PositivityTheory.Rg.Sw.FFTSteps.CA
