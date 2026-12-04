-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.coef_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:57:41.558731+00:00
-- url     : https://prove2.me/submissions/872c947e-0a91-4fc0-b588-60c24ad9fd1f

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (a s Lb : ℝ) (hs : |s| ≤ Lb) (ha : 2 * Lb ≤ |a|) (hL : 0 < Lb) :
    ‖((a : ℂ))⁻¹ - ((a + s : ℝ) : ℂ)⁻¹‖ ^ 2 ≤ 4 * Lb ^ 2 / a ^ 4 := by
  have ha0 : 0 < |a| := by linarith
  have has : |a| / 2 ≤ |a + s| := by
    have := abs_sub_abs_le_abs_sub a (-s)
    rw [sub_neg_eq_add, abs_neg] at this; linarith
  have has0 : 0 < |a + s| := by linarith
  have hne : a ≠ 0 := fun e => by rw [e, abs_zero] at ha0; exact lt_irrefl _ ha0
  have hne' : a + s ≠ 0 := fun e => by rw [e, abs_zero] at has0; exact lt_irrefl _ has0
  have e : ((a : ℂ))⁻¹ - ((a + s : ℝ) : ℂ)⁻¹ = ((s / (a * (a + s)) : ℝ) : ℂ) := by
    have hc : (a : ℂ) ≠ 0 := by exact_mod_cast hne
    have hc' : (a : ℂ) + s ≠ 0 := by exact_mod_cast hne'
    push_cast; field_simp; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : s ^ 2 ≤ Lb ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h2 : a ^ 2 ≤ 4 * (a + s) ^ 2 := by
    rw [← sq_abs a, ← sq_abs (a + s)]; nlinarith
  have : (a * (a + s)) ^ 2 = a ^ 2 * (a + s) ^ 2 := by ring
  rw [this]
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith [mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 ha2) (by positivity) (by positivity)]
end Formalism.FourierDecayAlt.P.MAx3.R
