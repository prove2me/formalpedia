-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.PsiB_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:16:04.802029+00:00
-- url     : https://prove2.me/submissions/02bf57c1-1b93-4fa3-a3cf-b95fd46fee4b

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
import Theorems.hex_e7.hex_3d.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_actB_eq
import Theorems.hex_3f.hex_d5.Thm_Formalism_FourierDecayAlt_P_G4_lowerUni_blk_iff
import Theorems.hex_99.hex_e1.Thm_Formalism_FourierDecayAlt_P_G4_lowerUni_conj
import Theorems.hex_0e.hex_25.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_blk_iff
import Theorems.hex_89.hex_06.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_inv
import Theorems.hex_d0.hex_9f.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_mul
import Theorems.hex_99.hex_82.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_upper
import Theorems.hex_d5.hex_2c.Thm_Formalism_FourierDecayAlt_P_G5_lowRow_mul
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
theorem _root_.solution (n : ℕ) (t c : ℂ) (ht : t ≠ 0) (hc : c ≠ 0) (k : UT n → ℂ) (q : BlockCoord n) :
    PsiB n (k, q) = actG (toM (ptBlock n t c)) (secB q) (kapB k) := by
  rw [actB_eq n t c ht hc]
  have h1 : IsLowerUni (lowRow q.1 * blk (wMat n * (upper k)⁻¹ * wMat n) 0 0 1) := by
    rw [G5.lowRow_mul, G4.lowerUni_blk_iff]
    exact ⟨G4.lowerUni_conj (G4.upperUni_inv (G4.upperUni_upper k)), rfl, rfl⟩
  have h2 : IsUpperUni (blk (upper k) 0 0 1 * blk (upper q.2.1) q.2.2 0 1) :=
    G4.upperUni_mul ((G4.upperUni_blk_iff _ _ _ _).2 ⟨G4.upperUni_upper _, rfl, rfl⟩)
      ((G4.upperUni_blk_iff _ _ _ _).2 ⟨G4.upperUni_upper _, rfl, rfl⟩)
  show (iL (coordU (lowRow q.1 * blk (wMat n * (upper k)⁻¹ * wMat n) 0 0 1)ᵀ),
    iU (coordU (blk (upper k) 0 0 1 * blk (upper q.2.1) q.2.2 0 1))) = _
  rw [iL_coordU h1, iU_coordU h2]
  rfl
end Formalism.MainNotions.InterlacingSignCuts.Gm
