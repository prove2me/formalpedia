-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.dL_sparse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:10:26.579574+00:00
-- url     : https://prove2.me/submissions/ef525814-e8f1-4670-8718-9b217d05da58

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
import Theorems.hex_5e.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx3_R_lsS_sum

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
theorem _root_.solution (P : M.Par) (w : List ℝ) (Y₁ Y₂ : ℝ) (e e' : Ix (Fin w.length)) (π π' : M.Ty P) :
    dL P w Y₁ Y₂ e e' π π' = ∑ n : Fin (wordP w).length,
      if π = π' ∧ (e ((wordP w).get n).intersection_update_fsHerm_neg_one = 0 ∧ e' ((wordP w).get n).intersection_update_fsHerm_neg_one = 1 ∧
          ∀ b, b ≠ ((wordP w).get n).intersection_update_fsHerm_neg_one → e b = e' b) then
        (((Y₁ : ℂ) - ((wordP w).get n).pt)⁻¹ - ((Y₂ : ℂ) - ((wordP w).get n).pt)⁻¹) *
          multS ((wordP w).take n) ((wordP w).get n).pt e'
      else 0 := by
  unfold dL
  rw [lsS_sum, lsS_sum, ← sum_sub_distrib]
  by_cases hp : π = π'
  · rw [if_pos hp]
    refine sum_congr rfl fun n _ => ?_
    unfold eUS
    by_cases hc : e ((wordP w).get n).intersection_update_fsHerm_neg_one = 0 ∧ e' ((wordP w).get n).intersection_update_fsHerm_neg_one = 1 ∧
        ∀ b, b ≠ ((wordP w).get n).intersection_update_fsHerm_neg_one → e b = e' b
    · rw [if_pos hc, if_pos ⟨hp, hc⟩]; simp; ring
    · rw [if_neg hc, if_neg fun h => hc h.2]; simp
  · rw [if_neg hp]
    exact (sum_eq_zero fun n _ => if_neg fun h => hp h.1).symm
end Formalism.FourierDecayAlt.P.MAx3.R
