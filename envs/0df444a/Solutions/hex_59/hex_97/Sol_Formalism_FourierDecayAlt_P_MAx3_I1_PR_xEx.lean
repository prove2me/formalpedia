-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I1.PR_xEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:36:30.321865+00:00
-- url     : https://prove2.me/submissions/f40b735f-e542-4663-8373-d25524807ff9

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
import Theorems.hex_76.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_mono
import Theorems.hex_c5.hex_4c.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_alg_affine
import Theorems.hex_18.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_prod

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Polynomial
noncomputable section
variable (P : M.Par) (D : DAlg P.r)
namespace Formalism.FourierDecayAlt.P.MAx3.I1
theorem _root_.solution (ex : Finset ℕ) (π : M.Ty P) : PR (fun s : ℝ => M.xEx P ex π (s : ℂ)) (P.k - 1) := by
  have h := PR_prod (R := ℂ) (Icc 1 (P.k - 1) \ ex) (fun i s => (s : ℂ) + (M.rho P π i : ℂ)) (fun _ => 1)
    (fun i _ => by simpa using PR_alg_affine (R := ℂ) (M.rho P π i : ℂ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  have hc : (Icc 1 (P.k - 1) \ ex).card ≤ P.k - 1 := by
    calc (Icc 1 (P.k - 1) \ ex).card ≤ (Icc 1 (P.k - 1)).card := Finset.card_le_card Finset.sdiff_subset
      _ = P.k - 1 := by simp
  simpa [M.xEx] using PR_mono h hc
end Formalism.FourierDecayAlt.P.MAx3.I1
