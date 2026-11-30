-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.vMarkovAt_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:56:15.243385+00:00
-- url     : https://prove2.me/submissions/b7382bdc-eeea-4d48-b6c4-8b0c1f7c97c4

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
import Theorems.hex_f1.hex_aa.Thm_Formalism_MainNotions_InterlacingSignCuts_le_supN
import Theorems.hex_52.hex_50.Thm_Formalism_MainNotions_InterlacingSignCuts_vMarkovAt_zero
import Theorems.hex_da.hex_8d.Thm_Formalism_MainNotions_InterlacingSignCuts_vmC_self
import Theorems.hex_47.hex_58.Thm_Formalism_FourierDecayAlt_P_chebyshev_leading_coeff_bound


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
theorem _root_.solution (n : ℕ) : VMarkovAt n n := by
  rcases n with _ | n'
  · exact vMarkovAt_zero 0
  intro p hp x _
  have hdeg : (derivative^[n' + 1] p).natDegree ≤ 0 :=
    (natDegree_iterate_derivative p (n' + 1)).trans (by omega)
  have hconst : (derivative^[n' + 1] p).eval x = ((n' + 1).factorial : ℝ) * p.coeff (n' + 1) := by
    rw [eq_C_of_natDegree_le_zero hdeg, eval_C, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul]
  have hev : ∀ y : ℝ, (∑ k : Fin (n' + 1 + 1), ((y : ℂ) ^ (k : ℕ)) • ((p.coeff (k : ℕ) : ℝ) : ℂ)) =
      ((p.eval y : ℝ) : ℂ) := by
    intro y
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * y ^ i)]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]
  have hB := Formalism.FourierDecayAlt.P.chebyshev_leading_coeff_bound ℂ (-1) 1 (n' + 1)
    (fun k : Fin (n' + 1 + 1) => ((p.coeff (k : ℕ) : ℝ) : ℂ)) (supN p) (by norm_num) (by omega)
    (fun j => by
      rw [hev, Complex.norm_real, Real.norm_eq_abs]
      refine le_supN p ?_
      have e : Formalism.SA.C.chebPt (-1) 1 (n' + 1) j = Real.cos (Real.pi * ((j : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) := by
        unfold Formalism.SA.C.chebPt; ring
      rw [e]
      exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hB' : |p.coeff (n' + 1)| ≤ 2 ^ n' * supN p := by
    have : ‖((p.coeff ((Fin.last (n' + 1) : Fin (n' + 1 + 1)) : ℕ) : ℝ) : ℂ)‖ = |p.coeff (n' + 1)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]; rfl
    rw [← this]
    refine hB.trans (le_of_eq ?_)
    have : (4 : ℝ) / (1 - (-1)) = 2 := by norm_num
    rw [this, pow_succ]; ring
  rw [hconst, vmC_self, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n' + 1).factorial : ℝ)), mul_assoc]
  exact mul_le_mul_of_nonneg_left hB' (by positivity)
end Formalism.MainNotions.InterlacingSignCuts
