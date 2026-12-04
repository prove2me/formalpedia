-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.logDeriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:39:29.383604+00:00
-- url     : https://prove2.me/submissions/5845fc20-a609-40f2-b0f3-eeaeaf72b09e

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_97.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tele_left
import Theorems.hex_59.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tele_right
import Theorems.hex_b7.hex_7a.Thm_Formalism_FourierDecayAlt_P_MAx3_R_sum_Icc_split3
import Theorems.hex_13.hex_3c.Thm_Formalism_FourierDecayAlt_P_MAx3_R_sum_Icc_split2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Finset
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (k l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k) (a b : ℕ → ℝ) (α β T : ℝ) (hαβ : α < β)
    (hab : ∀ j ∈ Icc 1 (k - 1), a j ≤ b j ∧ b j ≤ a (j + 1))
    (haL : ∀ i, 1 ≤ i → i < l → a i ≤ α) (haR : ∀ i, l < i → i ≤ k → β ≤ a i) (hal : a l ≤ α ∨ β ≤ a l)
    (hbL : ∀ j, 1 ≤ j → j < l → b j ≤ α) (hbR : ∀ j, l ≤ j → j ≤ k - 1 → β ≤ b j)
    (hT1 : α + (β - α) / 3 ≤ T) (hT2 : T ≤ β - (β - α) / 3) :
    |∑ i ∈ Icc 1 k, 1 / (T - a i) - ∑ j ∈ Icc 1 (k - 1), 1 / (T - b j)| ≤ 6 / (β - α) := by
  set D := (β - α) / 3 with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have h6 : 6 / (β - α) = 2 * (1 / D) := by rw [hD]; field_simp; ring
  rw [sum_Icc_split3 _ k l hl1 hlk, sum_Icc_split2 _ k l hl1 hlk]
  have hL := tele_left T D hDpos (fun n => a (1 + n)) (fun n => b (1 + n)) (l - 1)
    (fun j hj => (hab (1 + j) (by simp [mem_Icc]; omega)).1)
    (fun j hj => by have := (hab (1 + j) (by simp [mem_Icc]; omega)).2; rwa [show 1 + j + 1 = 1 + (j + 1) by ring] at this)
    (fun j hj => by have := hbL (1 + j) (by omega) (by omega); linarith)
  have hR := tele_right T D hDpos (fun n => a (l + 1 + n)) (fun n => b (l + n)) (k - l)
    (fun j hj => by have := (hab (l + j) (by simp [mem_Icc]; omega)).2; rwa [show l + j + 1 = l + 1 + j by ring] at this)
    (fun j hj => by
      have := (hab (l + 1 + j) (by simp [mem_Icc]; omega)).1
      show a (l + 1 + j) ≤ b (l + (j + 1))
      rw [show l + (j + 1) = l + 1 + j by ring]; exact this)
    (fun j hj => by have := hbR (l + j) (by omega) (by omega); linarith)
  have hmid : |1 / (T - a l)| ≤ 1 / D := by
    rcases hal with h | h
    · rw [abs_of_pos (one_div_pos.2 (by linarith))]
      exact one_div_le_one_div_of_le hDpos (by linarith)
    · rw [abs_of_neg (one_div_neg.2 (by linarith)), ← one_div_neg_eq_neg_one_div, neg_sub]
      exact one_div_le_one_div_of_le hDpos (by linarith)
  have eR : ∑ n ∈ range (k - l), 1 / (T - a (l + 1 + n)) - ∑ n ∈ range (k - l), 1 / (T - b (l + n)) =
      ∑ n ∈ range (k - l), (1 / (b (l + n) - T) - 1 / (a (l + 1 + n) - T)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [show T - a (l + 1 + n) = -(a (l + 1 + n) - T) by ring, show T - b (l + n) = -(b (l + n) - T) by ring,
      one_div_neg_eq_neg_one_div, one_div_neg_eq_neg_one_div]
    ring
  have eL : ∑ n ∈ range (l - 1), 1 / (T - a (1 + n)) - ∑ n ∈ range (l - 1), 1 / (T - b (1 + n)) =
      ∑ n ∈ range (l - 1), (1 / (T - a (1 + n)) - 1 / (T - b (1 + n))) := by
    rw [← sum_sub_distrib]
  have e : ∑ n ∈ range (l - 1), 1 / (T - a (1 + n)) + 1 / (T - a l) + ∑ n ∈ range (k - l), 1 / (T - a (l + 1 + n)) -
      (∑ n ∈ range (l - 1), 1 / (T - b (1 + n)) + ∑ n ∈ range (k - l), 1 / (T - b (l + n))) =
      (∑ n ∈ range (l - 1), 1 / (T - a (1 + n)) - ∑ n ∈ range (l - 1), 1 / (T - b (1 + n))) + 1 / (T - a l) +
      (∑ n ∈ range (k - l), 1 / (T - a (l + 1 + n)) - ∑ n ∈ range (k - l), 1 / (T - b (l + n))) := by ring
  rw [e, eL, eR, h6]
  rw [abs_le] at hmid ⊢
  constructor <;> linarith [hL.1, hL.2, hR.1, hR.2, hmid.1, hmid.2]
end Formalism.FourierDecayAlt.P.MAx3.R
