-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.PsiL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:22:46.453613+00:00
-- url     : https://prove2.me/submissions/ac47f05b-139d-4186-b04a-b90e568c42ef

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
import Theorems.hex_aa.hex_5f.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_iU_coordU
import Theorems.hex_d5.hex_af.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_iL_coordU
import Theorems.hex_33.hex_fe.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_actL_eq
import Theorems.hex_99.hex_e1.Thm_Formalism_FourierDecayAlt_P_G4_lowerUni_conj
import Theorems.hex_89.hex_06.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_inv
import Theorems.hex_d0.hex_9f.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_mul
import Theorems.hex_99.hex_82.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_upper
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
theorem _root_.solution (d : ℕ) (z : ℂ) (hz : z ≠ 0) (k q : UT d → ℂ) :
    PsiL d (k, q) = actG (toM (ptLong d z)) (secL q) (iU k) := by
  rw [actL_eq d z hz]
  have h1 : IsLowerUni (wMat d * (upper k)⁻¹ * wMat d) := G4.lowerUni_conj (G4.upperUni_inv (G4.upperUni_upper k))
  have h2 : IsUpperUni (upper k * upper q) := G4.upperUni_mul (G4.upperUni_upper _) (G4.upperUni_upper _)
  show (iL (coordU (wMat d * (upper k)⁻¹ * wMat d)ᵀ), iU (coordU (upper k * upper q))) = _
  rw [iL_coordU h1, iU_coordU h2]
  show _ = (toM (1 * (wMat d * (upper k)⁻¹ * wMat d)), toM (upper k * upper q))
  rw [Matrix.one_mul]
end Formalism.MainNotions.InterlacingSignCuts.Gm
