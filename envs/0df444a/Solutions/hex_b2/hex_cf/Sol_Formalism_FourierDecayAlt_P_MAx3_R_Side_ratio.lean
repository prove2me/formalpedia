-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.Side.ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:13:59.198537+00:00
-- url     : https://prove2.me/submissions/93c278a5-5d88-43b3-be8c-4ef1a08d5d2c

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
import Theorems.hex_a5.hex_18.Thm_Formalism_FourierDecayAlt_P_MAx3_R_hasDerivAt_ratioLin
import Theorems.hex_0e.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_dist_a
import Theorems.hex_ee.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_dist_b
import Theorems.hex_96.hex_1c.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_logDeriv
import Theorems.hex_0c.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ratF_ne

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
theorem _root_.solution (h : Side k l a b α β) (hl1 : 1 ≤ l) (hlk : l ≤ k) (hαβ : α < β) (Z₁ Z₂ : ℝ)
    (h1 : Z₁ ∈ Set.Icc (α + (β - α) / 3) (β - (β - α) / 3)) (h2 : Z₂ ∈ Set.Icc (α + (β - α) / 3) (β - (β - α) / 3)) :
    |ratF (Icc 1 k) (Icc 1 (k - 1)) a b Z₁| ≤ Real.exp 2 * |ratF (Icc 1 k) (Icc 1 (k - 1)) a b Z₂| := by
  set M := Set.Icc (α + (β - α) / 3) (β - (β - α) / 3)
  have hI : 0 < β - α := by linarith
  have hne : ∀ x ∈ M, ratF (Icc 1 k) (Icc 1 (k - 1)) a b x ≠ 0 := fun x hx => by
    apply ratF_ne
    · intro i hi e
      have := h.dist_a hl1 hlk hαβ x hx.1 hx.2 i hi; rw [e, sub_self, abs_zero] at this; linarith
    · intro j hj e
      have := h.dist_b hl1 hlk hαβ x hx.1 hx.2 j hj; rw [e, sub_self, abs_zero] at this; linarith
  have hder : ∀ x ∈ M, HasDerivWithinAt (fun x => Real.log (ratF (Icc 1 k) (Icc 1 (k - 1)) a b x))
      (∑ i ∈ Icc 1 k, 1 / (x - a i) - ∑ j ∈ Icc 1 (k - 1), 1 / (x - b j)) M x := by
    intro x hx
    have ha : ∀ i ∈ Icc 1 k, x ≠ a i := fun i hi e => by
      have := h.dist_a hl1 hlk hαβ x hx.1 hx.2 i hi; rw [e, sub_self, abs_zero] at this; linarith
    have hb : ∀ j ∈ Icc 1 (k - 1), x ≠ b j := fun j hj e => by
      have := h.dist_b hl1 hlk hαβ x hx.1 hx.2 j hj; rw [e, sub_self, abs_zero] at this; linarith
    have hd := (hasDerivAt_ratioLin _ _ a b x ha hb).log (hne x hx)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    have := hne x hx
    unfold ratF at this
    exact mul_div_cancel_left₀ _ this
  have hbound : ∀ x ∈ M, ‖∑ i ∈ Icc 1 k, 1 / (x - a i) - ∑ j ∈ Icc 1 (k - 1), 1 / (x - b j)‖ ≤ 6 / (β - α) :=
    fun x hx => by rw [Real.norm_eq_abs]; exact h.logDeriv hl1 hlk hαβ x hx.1 hx.2
  have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound h2 h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hdist : |Z₁ - Z₂| ≤ (β - α) / 3 := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hlog : Real.log |ratF (Icc 1 k) (Icc 1 (k - 1)) a b Z₁| ≤ Real.log |ratF (Icc 1 k) (Icc 1 (k - 1)) a b Z₂| + 2 := by
    rw [Real.log_abs, Real.log_abs]
    have := le_abs_self (Real.log (ratF (Icc 1 k) (Icc 1 (k - 1)) a b Z₁) - Real.log (ratF (Icc 1 k) (Icc 1 (k - 1)) a b Z₂))
    have h6 : 6 / (β - α) * |Z₁ - Z₂| ≤ 2 := by
      calc 6 / (β - α) * |Z₁ - Z₂| ≤ 6 / (β - α) * ((β - α) / 3) := by gcongr
        _ = 2 := by field_simp; ring
    linarith
  have hp1 : 0 < |ratF (Icc 1 k) (Icc 1 (k - 1)) a b Z₁| := abs_pos.2 (hne Z₁ h1)
  have hp2 : 0 < |ratF (Icc 1 k) (Icc 1 (k - 1)) a b Z₂| := abs_pos.2 (hne Z₂ h2)
  rw [← Real.log_le_log_iff hp1 (by positivity), Real.log_mul (by positivity) hp2.ne', Real.log_exp]
  linarith
end Side
end Formalism.FourierDecayAlt.P.MAx3.R
