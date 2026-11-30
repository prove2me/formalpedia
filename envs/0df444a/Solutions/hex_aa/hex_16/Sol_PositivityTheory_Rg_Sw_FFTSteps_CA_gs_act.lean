-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.gs_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:41:18.874148+00:00
-- url     : https://prove2.me/submissions/698c5c93-8ce7-47eb-8f34-c2f1c87892d9

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_ec.hex_00.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_sq_act
import Theorems.hex_da.hex_7b.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_gs_eq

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
theorem _root_.solution (c : ℝ) (u : Matrix (Fin m) (Fin m) ℂ) (hu : uᴴ * u = 1) (x : Fin m → Fin n → ℂ) :
    gs c (act u x) = gs c x := by
  rw [gs_eq, gs_eq, sq_act u hu]
end PositivityTheory.Rg.Sw.FFTSteps.CA
