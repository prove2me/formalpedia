-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.continuous_exp_strictUpper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:29:19.173682+00:00
-- url     : https://prove2.me/submissions/90ab8d3e-dca1-4652-bcdd-d399cfae7c0f

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_84.hex_43.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_strictUpper
import Theorems.hex_47.hex_1c.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_pow_eq_zero_of_SUk
import Theorems.hex_c7.hex_b5.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_exp_of_pow_eq_zero
import Theorems.hex_58.hex_52.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_continuous_strictUpper
import Theorems.hex_70.hex_63.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_continuous_series
import Theorems.hex_01.hex_8a.Thm_Formalism_FourierDecayAlt_P_G7_continuous_strictUpper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.G5
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
theorem _root_.solution (d : ℕ) :
    Continuous fun v : UT d → ℂ => NormedSpace.exp (strictUpper v) := by
  have h : (fun v : UT d → ℂ => NormedSpace.exp (strictUpper v)) =
      fun v => ∑ k ∈ Finset.range (d + 1), ((k.factorial : ℂ)⁻¹) • (strictUpper v) ^ k := by
    funext v
    exact exp_of_pow_eq_zero _ _ (pow_eq_zero_of_SUk (SUk_strictUpper v) (by omega))
  rw [h]
  exact (continuous_series _ _).comp (continuous_strictUpper d)
end Formalism.MainNotions.InterlacingSignCuts.Gm
