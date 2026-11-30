-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.evX_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:18:34.575122+00:00
-- url     : https://prove2.me/submissions/9b285c4c-b2d0-4961-9ae3-288024b2971c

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
theorem _root_.solution (P : PX m n) (x : Fin m → Fin n → ℂ) : evX P x = eval (pt x) P := rfl
end PositivityTheory.Rg.Sw.FFTSteps.CA
