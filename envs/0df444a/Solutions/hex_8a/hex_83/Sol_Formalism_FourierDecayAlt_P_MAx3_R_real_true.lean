-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.real_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:58:44.249292+00:00
-- url     : https://prove2.me/submissions/0271b217-f682-4c2f-b9be-c0188f4783a2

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
theorem _root_.solution (W c0 sY sYs phY phYs : ℝ) (hW : 0 ≤ W) (hc0 : 0 < c0) (hsY : 0 ≤ sY) (hsYs : 0 ≤ sYs)
    (hphY : 0 ≤ phY) (hphYs : 0 ≤ phYs)
    (hs : sY ≤ Real.exp 3 * sYs) (hph : phY ≤ Real.exp 2 * phYs) :
    W * (c0 * (sY * phY)) ≤ Real.exp 12 * (W * (c0 * (sYs * phYs))) := by
  have he : Real.exp 12 = Real.exp 3 * Real.exp 2 * Real.exp 7 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h7 : 1 ≤ Real.exp 7 := Real.one_le_exp (by norm_num)
  have key : sY * phY ≤ Real.exp 12 * (sYs * phYs) := by
    calc sY * phY ≤ (Real.exp 3 * sYs) * (Real.exp 2 * phYs) := by gcongr
      _ ≤ (Real.exp 3 * sYs) * (Real.exp 2 * phYs) * Real.exp 7 := le_mul_of_one_le_right (by positivity) h7
      _ = Real.exp 12 * (sYs * phYs) := by rw [he]; ring
  calc W * (c0 * (sY * phY)) ≤ W * (c0 * (Real.exp 12 * (sYs * phYs))) := by gcongr
    _ = Real.exp 12 * (W * (c0 * (sYs * phYs))) := by ring
end Formalism.FourierDecayAlt.P.MAx3.R
