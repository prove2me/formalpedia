-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.mc_fderiv_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:16:23.658144+00:00
-- url     : https://prove2.me/submissions/82a1f3a3-56ff-42aa-899a-4e389e0258dd

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_90.hex_c7.Thm_Formalism_FourierDecayAlt_P_JCx4_mc_precompR_lsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open MeasureTheory
open scoped Convolution
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ρ : V → ℝ) (hρ : Continuous ρ) (h : V → F) (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (Measure.addHaar : Measure V)] h) =
      ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (Measure.addHaar : Measure V)] (fderiv ℝ h) := by
  funext x
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := Measure.addHaar)
    hρ.locallyIntegrable hh x
  rw [hd.fderiv, mc_precompR_lsmul]
end Formalism.FourierDecayAlt.P.JCx4
