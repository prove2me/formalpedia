-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.q_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:00:40.443019+00:00
-- url     : https://prove2.me/submissions/fee8ae75-5534-4a81-9ed2-aacee506beba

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
import Theorems.hex_d4.hex_9b.Thm_Formalism_MainNotions_InterlacingSignCuts_rho_gt
import Theorems.hex_61.hex_f0.Thm_Formalism_MainNotions_InterlacingSignCuts_rho_lt
import Theorems.hex_85.hex_e4.Thm_Formalism_MainNotions_InterlacingSignCuts_factor_sign

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
variable {k0 : ℕ}
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution {u u' : Fin (k0 + 1) → ℝ} {ρ : Fin k0 → ℝ} (hu : Interlace u ρ) (hu' : Interlace u' ρ)
    (l : Fin (k0 + 1)) {Y T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (hc : (2 ≤ Y + u l ∧ Y + u' l ≤ -2) ∨ (2 ≤ Y + u' l ∧ Y + u l ≤ -2)) :
    0 < -(T * T') * ∏ i : Fin (k0 + 1), ((Y + 1 / 2 + u i) * (Y + 1 / 2 + u' i)) := by
  have hTT : 0 < T * T' := mul_pos hT hT'
  have hlt := l.isLt
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  have hpos : 0 < ∏ i ∈ Finset.univ.erase l, ((Y + 1 / 2 + u i) * (Y + 1 / 2 + u' i)) := by
    apply Finset.prod_pos
    intro i hi
    have hil : i ≠ l := Finset.ne_of_mem_erase hi
    have hilt := i.isLt
    rcases lt_or_gt_of_ne hil with h | h
    · have h' : i.val < l.val := h
      let j : Fin k0 := ⟨l.val - 1, by omega⟩
      have hjl : j.val < l.val := by
        show l.val - 1 < l.val
        omega
      have hij : i.val ≤ j.val := by
        show i.val ≤ l.val - 1
        omega
      have hf := (factor_sign hu hu' l hc j).1 hjl
      have a1 := rho_lt hu i j hij
      have a2 := rho_lt hu' i j hij
      apply mul_pos <;> linarith
    · have h' : l.val < i.val := h
      let j : Fin k0 := ⟨l.val, by omega⟩
      have hjl : l.val ≤ j.val := le_refl _
      have hij : j.val < i.val := h'
      have hf := (factor_sign hu hu' l hc j).2 hjl
      have a1 := rho_gt hu i j hij
      have a2 := rho_gt hu' i j hij
      apply mul_pos_of_neg_of_neg <;> linarith
  have hneg : (Y + 1 / 2 + u l) * (Y + 1 / 2 + u' l) < 0 := by
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hm := mul_neg_of_neg_of_pos hneg hpos
  have hm2 := mul_neg_of_pos_of_neg hTT hm
  linarith
end Formalism.MainNotions.InterlacingSignCuts
