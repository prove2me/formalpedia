-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.subR_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:01:32.44224+00:00
-- url     : https://prove2.me/submissions/d0008e27-f41e-4a52-a10f-6da846aea8bf

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_83.hex_20.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_mono_eq
import Theorems.hex_3f.hex_c0.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_C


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
variable (ε : Fin m → Bool)
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (v : Matrix (Fin m) (Fin m) ℂ) (s : (Fin m × Fin n × Bool) →₀ ℕ) (a : ℂ) :
    subR v (monomial s a : PX m n) = MvPolynomial.C a * subR v (monomial s 1) := by
  rw [mono_eq s a, map_mul, subR_C]
end PositivityTheory.Rg.Sw.FFTSteps.CA
