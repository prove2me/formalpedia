-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I1.polynomial_rate_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:24:12.135417+00:00
-- url     : https://prove2.me/submissions/5ee9dab5-515a-4105-9137-16a4810c7cea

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
import Theorems.hex_59.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_smul
import Theorems.hex_06.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_mul
import Theorems.hex_2b.hex_de.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_sum
import Theorems.hex_4d.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_star
import Theorems.hex_2a.hex_a9.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_PR_QQ
import Theorems.hex_57.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_polynomial_rate_vector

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
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Wd Matrix
noncomputable section
variable (P : M.Par) (D : DAlg P.r)
namespace Formalism.FourierDecayAlt.P.MAx3.I1
theorem _root_.solution (hk : 1 ≤ P.k) (l : ℕ) : PR (fun s : ℝ => C0 (startM P D l).QQ (sites P D) (s : ℂ)) (P.k + 2 * P.r + 1) := by
  refine PR_sum _ _ fun a _ => PR_sum _ _ fun b _ => ?_
  have h1 := PR_star (polynomial_rate_vector P D a)
  have h2 : PR (fun s : ℝ => (startM P D l).QQ (s : ℂ) a b) (P.k + 1) := by
    have := PR_smul (M.sgn P l) (PR_QQ P D hk a b)
    simpa [startM] using this
  exact PR_mono (PR_mul (PR_mul h1 h2) (polynomial_rate_vector P D b)) (by omega)
end Formalism.FourierDecayAlt.P.MAx3.I1
