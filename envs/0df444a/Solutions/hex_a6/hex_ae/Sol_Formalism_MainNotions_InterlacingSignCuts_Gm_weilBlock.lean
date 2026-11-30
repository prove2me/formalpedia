-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.weilBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:36:06.635352+00:00
-- url     : https://prove2.me/submissions/27cd4c31-e5a1-49fe-b50a-ade34a7b9f39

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
import Theorems.hex_89.hex_07.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_mp_iLU
import Theorems.hex_59.hex_13.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_mp_rmulU
import Theorems.hex_0f.hex_3c.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_exists_gamma
import Theorems.hex_79.hex_1a.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_gTC_eq
import Theorems.hex_21.hex_30.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_kapB_emb
import Theorems.hex_47.hex_02.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_secB_mem
import Theorems.hex_b0.hex_d9.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_PsiB_eq
import Theorems.hex_f2.hex_c0.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_kcB_act
import Theorems.hex_3e.hex_02.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_continuous_kcB
import Theorems.hex_f8.hex_d1.Thm_Formalism_FourierDecayAlt_P_G2_blk_cc
import Theorems.hex_80.hex_2f.Thm_Formalism_FourierDecayAlt_P_G3_wMat_mul_self
import Theorems.hex_54.hex_b4.Thm_Formalism_FourierDecayAlt_P_G4_blk_cc
import Theorems.hex_89.hex_06.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_inv
import Theorems.hex_3a.hex_9a.Thm_Formalism_FourierDecayAlt_P_G4_upper_coordU
import Theorems.hex_ed.hex_6d.Thm_Formalism_FourierDecayAlt_P_G5_blk_cc
import Theorems.hex_d9.hex_a6.Thm_Formalism_FourierDecayAlt_P_G5_coordU_upper
import Theorems.hex_68.hex_8c.Thm_Formalism_FourierDecayAlt_P_G5_wMat_mul_self
import Theorems.hex_66.hex_f3.Thm_Formalism_FourierDecayAlt_P_quotient_measure
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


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
theorem _root_.solution (hS : StabMeasBlock) (n : ℕ) (β t c : ℂ) (hβ : β ≠ 0) (ht : t ≠ 0) (hc : c ≠ 0)
    (ν : Measure (Msq (n + 1) × Msq (n + 1))) (hν : IsOrbMeas β (toM (ptBlock n t c)) ν) (hconc : ν (LUs (n + 1))ᶜ = 0) :
    ∃ γ, WeilData ((muLow (n + 1) β).prod (muUp (n + 1) β)) ν (muStab β (toM (ptBlock n t c)))
      (actG (toM (ptBlock n t c))) (LUs (n + 1)) (muPi β (UT n)) (muBlock β n) kapB (PsiB n) kcB γ := by
  obtain ⟨γ, hγm, hγi, hγ1⟩ := exists_gamma β hβ (UT n)
  refine ⟨γ, ?_⟩
  have hstab : muStab β (toM (ptBlock n t c)) = Measure.map (kapB (n := n)) (muPi β (UT n)) := by
    rw [← gTC_eq]; exact hS n β t c hβ ht hc
  have hmp : MeasurePreserving (PsiB n) ((muPi β (UT n)).prod (muBlock β n)) ((muLow (n + 1) β).prod (muUp (n + 1) β)) :=
    (mp_iLU (n + 1) β).comp (Formalism.FourierDecayAlt.P.quotient_measure n β)
  refine WeilData.mk hν hconc (kapB_emb n) hstab hmp (continuous_kcB n).measurable ?_ ?_ hγm hγi hγ1
  · intro k q
    rw [PsiB_eq n t c ht hc, (kcB_act n t c ht hc _ (secB_mem q) k).1]
    have : TL (secB q).1 = 1 := by
      ext i j
      show lowRow q.1 i.castSucc j.castSucc = _
      unfold lowRow
      rw [G5.blk_cc]
    rw [this, Matrix.mul_one, G5.wMat_mul_self, inv_one, Matrix.mul_one, G5.coordU_upper]
  · intro p hp
    have hB := (kcB_act n t c ht hc p hp 0).2
    have he : (fun k => kcB (actG (toM (ptBlock n t c)) p (kapB k))) =
        fun k => coordU (upper k * upper (coordU (wMat n * TL p.1 * wMat n)⁻¹)) := by
      funext k
      rw [(kcB_act n t c ht hc p hp k).1, G4.upper_coordU (G4.upperUni_inv hB)]
    rw [he]
    exact mp_rmulU β n _
end Formalism.MainNotions.InterlacingSignCuts.Gm
