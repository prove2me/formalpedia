-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.dom_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:01:17.780185+00:00
-- url     : https://prove2.me/submissions/a7be401d-488f-4fb2-9012-c7c07f064a64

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
import Theorems.hex_47.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_Wq_pos
import Theorems.hex_b7.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Dabs_pos
import Theorems.hex_01.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_comp_le
import Theorems.hex_c4.hex_26.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_dw_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution {w : List ℝ} {Y σ : ℝ} (hTT : 0 ≤ P.TT) (ε : ℝ) (hε : 0 < ε) (hσ : ((w.length + 1 : ℕ) : ℝ) ≤ σ)
    (K : Bool × Iota P w.length → ℝ) (Bd : Bool × Iota P w.length → Qp P.r P.TT → ℝ)
    (X : Qp P.r P.TT → Iota P w.length → ℂ) (hK : ∀ a, ‖kap' P l w a.1 a.2 Y‖ ≤ K a) {q : Qp P.r P.TT}
    (hg : ∀ a, ‖gL P l L w Y X q a‖ * Dabs q ^ (w.length + 1) ≤ Bd a q) :
    ‖LE.th ε σ (Gq P q) * LE.sq (baseQ P) (dwW P l (Y :: w)) (gL P l L w Y X) q‖ ≤
      ∑ a : Bool × Iota P w.length, |K a| * (ε⁻¹) ^ (w.length + 1) * (Bd a q) ^ 2 := by
  have hth0 : 0 ≤ LE.th ε σ (Gq P q) := by unfold LE.th; have := Gq_pos P q; positivity
  rw [Real.norm_eq_abs]
  unfold LE.sq
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have h1 := comp_le hTT ε σ (w.length + 1) hε hσ (|kap' P l w a.1 a.2 Y|) (gL P l L w Y X q a) q
  rw [abs_abs] at h1
  have hnn : 0 ≤ ‖gL P l L w Y X q a‖ * Dabs q ^ (w.length + 1) :=
    mul_nonneg (norm_nonneg _) (pow_nonneg (Dabs_pos hTT q).le _)
  have hKa : |kap' P l w a.1 a.2 Y| ≤ |K a| := (hK a).trans (le_abs_self _)
  have he : |LE.th ε σ (Gq P q) * (dwW P l (Y :: w) q a * ‖gL P l L w Y X q a‖ ^ 2)| =
      LE.th ε σ (Gq P q) * (Wq P q ^ (w.length + 1) * |kap' P l w a.1 a.2 Y|) * ‖gL P l L w Y X q a‖ ^ 2 := by
    rcases a with ⟨b, i⟩
    rw [abs_mul, abs_of_nonneg hth0, abs_mul, abs_pow, abs_norm, dw_eq, abs_mul, abs_pow,
      abs_of_pos (MAx3.Wq_pos P hTT q)]
    ring
  rw [he]
  refine h1.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right hKa (by positivity)) (pow_le_pow_left₀ hnn (hg a) 2)
    (sq_nonneg _) (by positivity)
end Formalism.FourierDecayAlt.P.MAx3.I4
