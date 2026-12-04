-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.prodRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:58:30.168158+00:00
-- url     : https://prove2.me/submissions/de7dc59e-ed1e-4906-89d7-2c79d2638171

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution {ι : Type} (T : Finset ι) (lam : ι → ℝ) (α β L Y s : ℝ) (hαβ : α < β)
    (hR : ∀ t ∈ T, -lam t ∉ Set.Ioo α β) (hL : 0 ≤ L) (hc : (T.card : ℝ) * L ≤ β - α) (hs : |s| ≤ L)
    (h3 : α + (β - α) / 3 ≤ Y + s) (h4 : Y + s ≤ β - (β - α) / 3) :
    |∏ t ∈ T, (Y + lam t)| ≤ Real.exp 3 * |∏ t ∈ T, (Y + s + lam t)| := by
  have hI : 0 < β - α := by linarith
  rw [Finset.abs_prod, Finset.abs_prod]
  have hx0 : 0 ≤ 3 * L / (β - α) := by positivity
  have hfac : ∀ t ∈ T, |Y + lam t| ≤ (1 + 3 * L / (β - α)) * |Y + s + lam t| := by
    intro t ht
    have hdist : (β - α) / 3 ≤ |Y + s + lam t| := by
      by_contra hc'
      push Not at hc'
      apply hR t ht
      rw [abs_lt] at hc'
      constructor <;> linarith [hc'.1, hc'.2]
    have h5 : |Y + lam t| ≤ |Y + s + lam t| + |s| := by
      rcases abs_cases (Y + lam t) with h | h <;> rcases abs_cases (Y + s + lam t) with h' | h' <;>
        rcases abs_cases s with h'' | h'' <;> linarith [h.1, h'.1, h''.1]
    have h3L : L ≤ 3 * L / (β - α) * |Y + s + lam t| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hI]; nlinarith
    nlinarith
  calc ∏ t ∈ T, |Y + lam t| ≤ ∏ t ∈ T, (1 + 3 * L / (β - α)) * |Y + s + lam t| :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) hfac
    _ = (1 + 3 * L / (β - α)) ^ T.card * ∏ t ∈ T, |Y + s + lam t| := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ Real.exp 3 * ∏ t ∈ T, |Y + s + lam t| := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        have h6 : 1 + 3 * L / (β - α) ≤ Real.exp (3 * L / (β - α)) := by
          linarith [Real.add_one_le_exp (3 * L / (β - α))]
        calc (1 + 3 * L / (β - α)) ^ T.card ≤ (Real.exp (3 * L / (β - α))) ^ T.card :=
              pow_le_pow_left₀ (by positivity) h6 _
          _ = Real.exp (T.card * (3 * L / (β - α))) := by rw [Real.exp_nat_mul]
          _ ≤ Real.exp 3 := by
              apply Real.exp_le_exp.mpr
              rw [mul_div_assoc', div_le_iff₀ hI]; nlinarith
end Formalism.FourierDecayAlt.P.MAx3.R
