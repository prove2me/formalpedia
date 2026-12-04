-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.Side.deriv_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:19:48.573367+00:00
-- url     : https://prove2.me/submissions/6ed56b2a-e74e-498a-b3a7-c81b79e0ab78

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
import Theorems.hex_c6.hex_14.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ratF_deriv_id
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_0e.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_dist_a
import Theorems.hex_ee.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_dist_b
import Theorems.hex_96.hex_1c.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_logDeriv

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
variable {k l : ℕ} {a b : ℕ → ℝ} {α β : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx3.R
namespace Side
theorem _root_.solution (h : Side k l a b α β) (hl1 : 1 ≤ l) (hlk : l ≤ k) (hαβ : α < β) (T : ℝ)
    (hT1 : α + (β - α) / 3 ≤ T) (hT2 : T ≤ β - (β - α) / 3) :
    1 + ∑ j ∈ Icc 1 (k - 1), resA (Icc 1 k) (Icc 1 (k - 1)) a b j / (T - b j) ^ 2 ≤
      6 / (β - α) * |ratF (Icc 1 k) (Icc 1 (k - 1)) a b T| := by
  have hD : 0 < (β - α) / 3 := by linarith
  have ha : ∀ i ∈ Icc 1 k, T ≠ a i := fun i hi e => by
    have := h.dist_a hl1 hlk hαβ T hT1 hT2 i hi; rw [e, sub_self, abs_zero] at this; linarith
  have hb : ∀ j ∈ Icc 1 (k - 1), T ≠ b j := fun j hj e => by
    have := h.dist_b hl1 hlk hαβ T hT1 hT2 j hj; rw [e, sub_self, abs_zero] at this; linarith
  rw [ratF_deriv_id _ _ a b (Side.card (by omega)) h.inj T ha hb]
  calc ratF (Icc 1 k) (Icc 1 (k - 1)) a b T * (∑ i ∈ Icc 1 k, 1 / (T - a i) - ∑ j ∈ Icc 1 (k - 1), 1 / (T - b j))
      ≤ |ratF (Icc 1 k) (Icc 1 (k - 1)) a b T * (∑ i ∈ Icc 1 k, 1 / (T - a i) - ∑ j ∈ Icc 1 (k - 1), 1 / (T - b j))| :=
        le_abs_self _
    _ = |ratF (Icc 1 k) (Icc 1 (k - 1)) a b T| * |∑ i ∈ Icc 1 k, 1 / (T - a i) - ∑ j ∈ Icc 1 (k - 1), 1 / (T - b j)| :=
        abs_mul _ _
    _ ≤ |ratF (Icc 1 k) (Icc 1 (k - 1)) a b T| * (6 / (β - α)) :=
        mul_le_mul_of_nonneg_left (h.logDeriv hl1 hlk hαβ T hT1 hT2) (abs_nonneg _)
    _ = 6 / (β - α) * |ratF (Icc 1 k) (Icc 1 (k - 1)) a b T| := mul_comm _ _
end Side
end Formalism.FourierDecayAlt.P.MAx3.R
