-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.fn_Dpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:46:16.422739+00:00
-- url     : https://prove2.me/submissions/9b618f38-4f54-41f8-98b3-5df3edcd36fe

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
import Theorems.hex_c5.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_isFn_mul
import Theorems.hex_db.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_isFn_pow
import Theorems.hex_86.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_fn_Di
import Theorems.hex_27.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_fn_Dbi
import Theorems.hex_bf.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_norm_Di
import Theorems.hex_5b.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_norm_Dbi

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
variable (hTTp : 0 < P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (i i' : ℕ) : ∃ v : Qp P.r P.TT → ℂ, IsFn (L.Di ^ i * L.Dbi ^ i') v ∧
    ∀ q, ‖v q‖ * Dabs q ^ (i + i') = 1 := by
  refine ⟨_, isFn_mul (isFn_pow (fn_Di hTTp hL) i) (isFn_pow (fn_Dbi hTTp hL) i'), fun q => ?_⟩
  rw [norm_mul, norm_pow, norm_pow, pow_add]
  calc ‖(q.1.2)⁻¹ * ∏ l, (q.1.1 l)⁻¹‖ ^ i * ‖(conj q.1.2)⁻¹ * ∏ l, (conj (q.1.1 l))⁻¹‖ ^ i' *
        (Dabs q ^ i * Dabs q ^ i') = (‖(q.1.2)⁻¹ * ∏ l, (q.1.1 l)⁻¹‖ * Dabs q) ^ i *
        (‖(conj q.1.2)⁻¹ * ∏ l, (conj (q.1.1 l))⁻¹‖ * Dabs q) ^ i' := by ring
    _ = 1 := by rw [norm_Di hTTp hL, norm_Dbi hTTp hL, one_pow, one_pow, one_mul]
end Formalism.FourierDecayAlt.P.MAx3.I4
