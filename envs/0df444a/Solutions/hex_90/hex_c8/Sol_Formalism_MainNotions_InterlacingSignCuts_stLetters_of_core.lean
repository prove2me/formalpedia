-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.stLetters_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:12:28.62013+00:00
-- url     : https://prove2.me/submissions/7bb2cf3e-8adf-423a-8cf2-423ea6185d0e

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
import Theorems.hex_20.hex_eb.Thm_Formalism_MainNotions_InterlacingSignCuts_rep_opMatMul
import Theorems.hex_c8.hex_04.Thm_Formalism_MainNotions_InterlacingSignCuts_rep_transpose
import Theorems.hex_fa.hex_3f.Thm_Formalism_MainNotions_InterlacingSignCuts_rep_Tmat
import Theorems.hex_0b.hex_44.Thm_Formalism_MainNotions_InterlacingSignCuts_rep_TmatV
import Theorems.hex_39.hex_a9.Thm_Formalism_MainNotions_InterlacingSignCuts_rep_TmatStar
import Theorems.hex_d2.hex_2f.Thm_Formalism_MainNotions_InterlacingSignCuts_rep_Jop
import Theorems.hex_37.hex_1c.Thm_Formalism_MainNotions_InterlacingSignCuts_rep_op4Mul
import Theorems.hex_cd.hex_d2.Thm_Formalism_MainNotions_InterlacingSignCuts_rep_tens1
import Theorems.hex_92.hex_40.Thm_Formalism_MainNotions_InterlacingSignCuts_rep_tens2
import Theorems.hex_28.hex_fd.Thm_Formalism_MainNotions_InterlacingSignCuts_rep_Rh
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_51.hex_4b.Thm_Formalism_YangianSpanCharacter_Final_B_RTTReal
import Theorems.hex_57.hex_93.Thm_Formalism_YangianSpanCharacter_Final_B_TJTReal
import Theorems.hex_60.hex_f4.Thm_Formalism_YangianSpanCharacter_Final_B_TvJTsReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
open Formalism.QuantumDeterminants Formalism.YangianSpanCharacter.T
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution : Formalism.MainNotions.S.UnitaryLevelOperators.stLetters := by
  intro m E _ _ l f hf
  refine ⟨fun Y a b => ⟨?_, ?_⟩, fun Y Y' _ p q => ?_⟩
  · have h := rep_opMatMul (rep_opMatMul (rep_transpose (rep_Tmat (E := E) l (Y + 1))) rep_Jop) (rep_Tmat l Y) a b ⟨f, hf⟩
    rw [Formalism.YangianSpanCharacter.Final.B_TJTReal m E l Y] at h
    exact h.trans (rep_Jop a b ⟨f, hf⟩).symm
  · have h := rep_opMatMul (rep_opMatMul (rep_TmatV (E := E) l (Y + 1)) rep_Jop) (rep_TmatStar l Y) a b ⟨f, hf⟩
    rw [Formalism.YangianSpanCharacter.Final.B_TvJTsReal m E l Y] at h
    exact h.trans (rep_Jop a b ⟨f, hf⟩).symm
  · have h1 := rep_op4Mul (rep_op4Mul (rep_Rh (m := m) (E := E) (Y' - Y)) (rep_tens1 l Y')) (rep_tens2 l Y) p q ⟨f, hf⟩
    have h2 := rep_op4Mul (rep_op4Mul (rep_tens2 (E := E) l Y) (rep_tens1 l Y')) (rep_Rh (Y' - Y)) p q ⟨f, hf⟩
    rw [Matrix.smul_mul, Matrix.smul_mul, Formalism.YangianSpanCharacter.Final.B_RTTReal m E l Y Y', ← Matrix.mul_smul] at h1
    exact h1.trans h2.symm
end Formalism.MainNotions.InterlacingSignCuts
