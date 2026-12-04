-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.apply_matrix_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:36:19.631482+00:00
-- url     : https://prove2.me/submissions/fb2aef67-241b-486f-844a-bee99f601a59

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
import Theorems.hex_c0.hex_29.Thm_Formalism_FourierDecayAlt_P_MAx3_F_ixOf_iotaOf
import Theorems.hex_8b.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_mul
import Theorems.hex_64.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_sum
import Theorems.hex_2d.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_sum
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution {N : ℕ} (Mx : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) (g : Ix (Fin N) → A P (DQ P)) (j : M.Ty P → SmQ P.r P.TT)
    (U : Qp P.r P.TT → Iota P N → ℂ)
    (hU : ∀ i q, U q i = evQ P (actA P (g (ixOf P N i).1) j (ixOf P N i).2) q) (q : Qp P.r P.TT) (i : Iota P N) :
    wordModuleApply P Mx U q i = evQ P (actA P (∑ e', Mx (ixOf P N i).1 e' * g e') j (ixOf P N i).2) q := by
  have h1 : ∀ e' π', toSm P (fun q' => U q' (iotaOf P N e' π')) = actA P (g e') j π' := by
    intro e' π'
    have : (fun q' => U q' (iotaOf P N e' π')) = evQ P (actA P (g e') j π') := funext fun q' => by
      rw [hU, ixOf_iotaOf]
    rw [this]
    exact MAx2.Jet.toSm_ev P _
  unfold wordModuleApply
  simp only [h1]
  rw [actA_sum, Finset.sum_apply, MAx2.Jet.evQ_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [actA_mul]
  show _ = evQ P (∑ π', ((Mx (ixOf P N i).1 e') (ixOf P N i).2 π').1 (actA P (g e') j π')) q
  exact (MAx2.Jet.evQ_sum P _ _ q).symm
end Formalism.FourierDecayAlt.P.MAx3.F
