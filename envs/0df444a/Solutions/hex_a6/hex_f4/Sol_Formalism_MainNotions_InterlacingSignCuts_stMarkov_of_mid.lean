-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.stMarkov_of_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:07:33.729568+00:00
-- url     : https://prove2.me/submissions/2c246b0e-234a-4056-872a-ae8e9bf12fe8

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
import Theorems.hex_1f.hex_24.Thm_Formalism_MainNotions_InterlacingSignCuts_stMarkov_iff
import Theorems.hex_52.hex_50.Thm_Formalism_MainNotions_InterlacingSignCuts_vMarkovAt_zero
import Theorems.hex_d0.hex_de.Thm_Formalism_MainNotions_InterlacingSignCuts_vMarkovAt_one
import Theorems.hex_b1.hex_46.Thm_Formalism_MainNotions_InterlacingSignCuts_vMarkovAt_self
import Theorems.hex_ff.hex_52.Thm_Formalism_MainNotions_InterlacingSignCuts_end_one
import Theorems.hex_31.hex_3e.Thm_Formalism_MainNotions_InterlacingSignCuts_end_neg_one
import Theorems.hex_fe.hex_e5.Thm_Formalism_MainNotions_InterlacingSignCuts_vMarkovAt_pred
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
open Polynomial Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution
    (h : ∀ n k : ℕ, 2 ≤ k → k + 2 ≤ n → ∀ p : ℝ[X], p.natDegree ≤ n → ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      |(derivative^[k] p).eval x| ≤ vmC n k * supN p) : Formalism.MainNotions.S.UnitaryLevelOperators.stMarkov := by
  rw [stMarkov_iff]
  intro n k hk p hp x hx
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · exact vMarkovAt_zero n p hp x hx
    · exact vMarkovAt_one n p hp x hx
  rcases Nat.lt_or_ge (k + 1) n with hkn | hkn
  · rcases eq_or_lt_of_le hx.1 with h1 | h1
    · rw [← h1]
      exact end_neg_one n k p hp
    rcases eq_or_lt_of_le hx.2 with h2 | h2
    · rw [h2]
      exact end_one n k p hp
    exact h n k hk2 (by omega) p hp x ⟨h1, h2⟩
  · rcases eq_or_lt_of_le hk with hkn' | hkn'
    · subst hkn'
      exact vMarkovAt_self k p hp x hx
    · have hn : n = k + 1 := by omega
      subst hn
      exact vMarkovAt_pred k p hp x hx
end Formalism.MainNotions.InterlacingSignCuts
