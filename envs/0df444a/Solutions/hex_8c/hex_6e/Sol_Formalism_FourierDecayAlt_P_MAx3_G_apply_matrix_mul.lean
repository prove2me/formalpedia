-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.G.apply_matrix_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:36:24.898337+00:00
-- url     : https://prove2.me/submissions/e8415065-67d2-43ab-a5f1-7bce535e766b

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
import Theorems.hex_80.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx3_apply_matrix_eval
import Theorems.hex_4d.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx3_G_actS_mul
import Theorems.hex_7d.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_action
import Theorems.hex_ea.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_toSm_ev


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.G
theorem _root_.solution {N : ℕ} (b c : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) (U : Qp P.r P.TT → Iota P N → ℂ)
    (q : Qp P.r P.TT) (i : Iota P N) : wordModuleApply P (b * c) U q i = wordModuleApply P b (wordModuleApply P c U) q i := by
  have hin : ∀ e'' π'', toSm P (fun q' => wordModuleApply P c U q' (iotaOf P N e'' π'')) =
      ∑ e', ∑ π', ((c e'' e') π'' π').1 (toSm P fun q' => U q' (iotaOf P N e' π')) := by
    intro e'' π''
    have h : (fun q' => wordModuleApply P c U q' (iotaOf P N e'' π'')) = evQ P (∑ e', ∑ π',
        ((c (ixOf P N (iotaOf P N e'' π'')).1 e') (ixOf P N (iotaOf P N e'' π'')).2 π').1
          (toSm P fun q' => U q' (iotaOf P N e' π'))) := funext fun q' => apply_matrix_eval P c U q' _
    rw [h, MAx2.Jet.toSm_ev, ixOf_iotaOf]
    rfl
  have hG : actS P c (fun p => toSm P fun q' => U q' (iotaOf P N p.1 p.2)) =
      fun p => toSm P fun q' => wordModuleApply P c U q' (iotaOf P N p.1 p.2) := by
    funext p; rw [hin]; rfl
  rw [apply_matrix_action P (b * c), apply_matrix_action P b (wordModuleApply P c U), actS_mul, hG]
end Formalism.FourierDecayAlt.P.MAx3.G
