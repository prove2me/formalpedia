-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.coef2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:57:55.244774+00:00
-- url     : https://prove2.me/submissions/dc280ddd-6ca8-4627-81dc-a2473013a859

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
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (Y s p Lb : ℝ) (hL : 0 < Lb) (hs : |s| ≤ Lb) (h1 : Lb ≤ Y - p) (h2 : Lb ≤ Y + s - p) :
    ‖(((Y : ℂ) - (p : ℂ))⁻¹ - (((Y + s : ℝ) : ℂ) - (p : ℂ))⁻¹)‖ ^ 2 ≤ 1 / Lb ^ 2 := by
  have hne1 : Y - p ≠ 0 := by intro e; linarith
  have hne2 : Y + s - p ≠ 0 := by intro e; linarith
  have e : ((Y : ℂ) - (p : ℂ))⁻¹ - (((Y + s : ℝ) : ℂ) - (p : ℂ))⁻¹ = ((s / ((Y - p) * (Y + s - p)) : ℝ) : ℂ) := by
    have hc1 : (Y : ℂ) - p ≠ 0 := by exact_mod_cast hne1
    have hc2 : (Y : ℂ) + s - p ≠ 0 := by exact_mod_cast hne2
    push_cast; field_simp; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hs2 : s ^ 2 ≤ Lb ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hd : Lb ^ 2 * Lb ^ 2 ≤ ((Y - p) * (Y + s - p)) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ hL.le h1 2) (pow_le_pow_left₀ hL.le h2 2) (by positivity) (by positivity)
  nlinarith [sq_nonneg (Lb ^ 2)]
end Formalism.FourierDecayAlt.P.MAx3.R
