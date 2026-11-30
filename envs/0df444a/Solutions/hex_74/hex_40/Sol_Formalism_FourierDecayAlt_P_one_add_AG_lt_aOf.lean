-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.one_add_AG_lt_aOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:33:05.799706+00:00
-- url     : https://prove2.me/submissions/91706644-10f9-4e44-b49f-163b4e3e51b1

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_b4.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_IntegrandCont
import Definitions.hex_da.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_IsHaarOnUWsetOfIsHaarOnOfUnivEqOne
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
import Definitions.hex_cf.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_BesselIntegralConvergenceOfGrowth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution {k r : ℕ} {h : ℝ} (hOK : Formalism.FourierDecayAlt.ThreeDimData.GapOK k r h) :
    1 + Formalism.FourierDecayAlt.ThreeDimData.AG k r < Formalism.FourierDecayAlt.ThreeDimData.aOf r h := by
  obtain ⟨-, -, -, h4⟩ := hOK
  have hAG : 0 ≤ Formalism.FourierDecayAlt.ThreeDimData.AG k r := by
    unfold Formalism.FourierDecayAlt.ThreeDimData.AG
    positivity
  have h0 : 0 ≤ 9 * ((r : ℝ) + 1) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  linarith
end Formalism.FourierDecayAlt.P
