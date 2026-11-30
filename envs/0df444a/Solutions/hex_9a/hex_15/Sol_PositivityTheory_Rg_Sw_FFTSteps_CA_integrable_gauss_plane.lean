-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.integrable_gauss_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:01:32.374191+00:00
-- url     : https://prove2.me/submissions/62cfc742-9504-45c3-b711-630d277343db

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_cd.hex_b5.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_integral_gauss_plane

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
theorem _root_.solution {b : ℝ} (hb : 0 < b) : Integrable (fun z : ℂ => Real.exp (-(b * ‖z‖ ^ 2))) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_gauss_plane hb] at h0
  exact (div_pos Real.pi_pos hb).ne' h0
end PositivityTheory.Rg.Sw.FFTSteps.CA
