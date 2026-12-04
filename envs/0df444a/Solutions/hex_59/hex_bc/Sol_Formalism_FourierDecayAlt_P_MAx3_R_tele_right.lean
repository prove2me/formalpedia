-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.tele_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:58:53.007158+00:00
-- url     : https://prove2.me/submissions/4e29de78-fdde-450f-877e-d62d1ef8e243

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
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ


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
theorem _root_.solution (T D : ℝ) (hD : 0 < D) (A B : ℕ → ℝ) : ∀ n : ℕ,
    (∀ j < n, B j ≤ A j) → (∀ j, j + 1 < n → A j ≤ B (j + 1)) → (∀ j < n, D ≤ B j - T) →
    0 ≤ ∑ j ∈ range n, (1 / (B j - T) - 1 / (A j - T)) ∧
      ∑ j ∈ range n, (1 / (B j - T) - 1 / (A j - T)) ≤ 1 / D := by
  intro n h1 h2 h3
  have key : ∀ m, m ≤ n → 0 < m →
      ∑ j ∈ range m, (1 / (B j - T) - 1 / (A j - T)) ≤ 1 / (B 0 - T) - 1 / (A (m - 1) - T) ∧
        0 ≤ ∑ j ∈ range m, (1 / (B j - T) - 1 / (A j - T)) := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro hm _
      have hBm : D ≤ B m - T := h3 m (by omega)
      have hAm : B m ≤ A m := h1 m (by omega)
      have hterm : 0 ≤ 1 / (B m - T) - 1 / (A m - T) := by
        rw [sub_nonneg]; apply one_div_le_one_div_of_le (by linarith); linarith
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp only [zero_add, range_one, sum_singleton, Nat.sub_self]
        exact ⟨le_refl _, hterm⟩
      · obtain ⟨ih1, ih2⟩ := ih (by omega) hm0
        rw [sum_range_succ]
        have hA' : A (m - 1) ≤ B m := by have := h2 (m - 1) (by omega); rwa [Nat.sub_add_cancel hm0] at this
        have hBm1 : D ≤ B (m - 1) - T := h3 (m - 1) (by omega)
        have hAm1 : B (m - 1) ≤ A (m - 1) := h1 (m - 1) (by omega)
        have hmono : 1 / (B m - T) ≤ 1 / (A (m - 1) - T) := one_div_le_one_div_of_le (by linarith) (by linarith)
        refine ⟨?_, by linarith⟩
        simp only [Nat.add_sub_cancel]
        linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [range_zero, sum_empty]
    exact ⟨le_refl _, by positivity⟩
  · obtain ⟨k1, k2⟩ := key n le_rfl hn
    refine ⟨k2, ?_⟩
    have hAn : 0 < 1 / (A (n - 1) - T) := by
      have := h1 (n - 1) (by omega); have := h3 (n - 1) (by omega); apply one_div_pos.2; linarith
    have hB0 : 1 / (B 0 - T) ≤ 1 / D := one_div_le_one_div_of_le hD (h3 0 hn)
    linarith
end Formalism.FourierDecayAlt.P.MAx3.R
