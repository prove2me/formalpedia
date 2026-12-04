-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.H.gen_DD_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:10:12.261525+00:00
-- url     : https://prove2.me/submissions/d7ff2ef2-1d2c-4248-bdfa-f1ea46564f17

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
import Theorems.hex_77.hex_2d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDrb
import Theorems.hex_5b.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memD
import Theorems.hex_63.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDi
import Theorems.hex_b6.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDbi
import Theorems.hex_29.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_hat_Dbi
import Theorems.hex_5c.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_raising_mul_D
import Theorems.hex_42.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDrb
import Theorems.hex_94.hex_27.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memD
import Theorems.hex_e1.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDi
import Theorems.hex_0f.hex_94.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDbi
import Theorems.hex_7b.hex_14.Thm_Formalism_FourierDecayAlt_P_MAx3_H_hat_Dbi
import Theorems.hex_da.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_H_raising_mul_D

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.MAx3.H
theorem _root_.solution (Y : ℂ) : L.R0 Y * (L.D * L.Dbi) = L.D * L.Dbi * L.R0 (Y + 1) +
    L.TT • (L.D * L.Dbi * (L.Drb * L.Di) * L.Ahat (Y + 1)) := by
  have hf : L.D * (L.Drb * L.Di) * L.Dbi = L.D * L.Dbi * (L.Drb * L.Di) := by
    have := congrArg Subtype.val (show e L _ (memD L) * (e L _ (memDrb L) * e L _ (memDi L)) * e L _ (memDbi L) =
      e L _ (memD L) * e L _ (memDbi L) * (e L _ (memDrb L) * e L _ (memDi L)) by ring)
    simpa [e] using this
  calc L.R0 Y * (L.D * L.Dbi) = L.R0 Y * L.D * L.Dbi := (mul_assoc _ _ _).symm
    _ = L.D * (L.R0 (Y + 1) * L.Dbi) + L.TT • (L.D * (L.Drb * L.Di) * (L.Ahat (Y + 1) * L.Dbi)) := by
        rw [raising_mul_D, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
    _ = _ := by
        rw [← (hat_Dbi L (Y + 1)).1, ← (hat_Dbi L (Y + 1)).2, ← mul_assoc (L.D * (L.Drb * L.Di)), hf]
        simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.MAx3.H
