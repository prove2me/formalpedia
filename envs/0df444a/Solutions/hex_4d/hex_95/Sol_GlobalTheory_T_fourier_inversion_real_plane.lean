-- Prove2me | solution 1 for GlobalTheory.T.fourier_inversion_real_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T21:09:37.374357+00:00
-- url     : https://prove2.me/submissions/aa9f417f-60b4-46f5-9de6-df2e82cee441

import Mathlib
import Definitions.hex_a5.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierInversionProd
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_ff.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussTubeOfTubeGood
import Definitions.hex_0a.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierInversionProdStatement
import Theorems.hex_e4.hex_de.Thm_GlobalTheory_CompanionTheory_TubeFourier_fourier_inversion_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology PositivityTheory.RgEis GlobalTheory.CompanionTheory.TubeFourier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (h : ℝ × ℝ → X), Continuous h → Integrable h → Integrable (fun t : ℝ × ℝ => ∫ y : ℝ × ℝ, Complex.exp (-(Complex.I * ((rdot y t : ℝ) : ℂ))) • h y) → ∀ y : ℝ × ℝ, h y = (((2 * Real.pi) ^ 2 : ℂ)⁻¹) • ∫ t : ℝ × ℝ, Complex.exp (Complex.I * ((rdot y t : ℝ) : ℂ)) • ∫ y' : ℝ × ℝ, Complex.exp (-(Complex.I * ((rdot y' t : ℝ) : ℂ))) • h y' := by
  first | exact @GlobalTheory.CompanionTheory.TubeFourier.fourier_inversion_prod | exact GlobalTheory.CompanionTheory.TubeFourier.fourier_inversion_prod | (intros; apply GlobalTheory.CompanionTheory.TubeFourier.fourier_inversion_prod <;> assumption)
end _root_.GlobalTheory.T
