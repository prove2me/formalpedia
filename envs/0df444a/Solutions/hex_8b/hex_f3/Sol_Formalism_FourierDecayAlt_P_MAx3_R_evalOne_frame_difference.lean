-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.evalOne_frame_difference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:23:47.201609+00:00
-- url     : https://prove2.me/submissions/0acdb797-0c89-48a2-8c8c-819d63c8408f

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
import Theorems.hex_de.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_sub
import Theorems.hex_0e.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_zero
import Theorems.hex_81.hex_7a.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_smul
import Theorems.hex_80.hex_9e.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_sum
import Theorems.hex_3b.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_scalar_matrix
import Theorems.hex_6c.hex_95.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_mul_scalar_matrix
import Theorems.hex_e1.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_shift_piece
import Theorems.hex_d4.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx3_R_io_mult_apply
import Theorems.hex_f8.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_R_letterSum_eq
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
theorem _root_.solution (P : M.Par) (w : List ℝ) (L : R.LevelData (A P (DQ P)) P.r) (hL : IsModelLevel P (DQ P) L)
    (Y₁ Y₂ : ℝ) (q : Qp P.r P.TT) (e e' : Ix (Fin w.length)) (π π' : M.Ty P) :
    ev1 P ((eeF P w L (Y₁ : ℂ) - eeF P w L (Y₂ : ℂ)) e e' π π') q =
      dSS P w Y₁ Y₂ q e e' π π' - dL P w Y₁ Y₂ e e' π π' := by
  obtain ⟨_, _, _, _, _, _, hz, _, _, hzbi, _⟩ := hL
  have hsplit : ∀ (X₁ X₂ K Z₁ Z₂ : SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))), (K + X₁ - Z₁) - (K + X₂ - Z₂) = (X₁ - X₂) - (Z₁ - Z₂) :=
    fun _ _ _ _ _ => by abel
  unfold eeF
  rw [hsplit, ← sum_sub_distrib, letterSum_eq, letterSum_eq]
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.of_apply, ← sub_smul]
  rw [evalOne_sub, evalOne_sum]
  unfold dSS dL
  congr 1
  · by_cases he : e = e'
    · rw [if_pos he]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_apply, Matrix.smul_apply, evalOne_smul, io_mult_apply, if_pos he, evalOne_mul_scalar_matrix, hz, hzbi,
        ZJ, evalOne_shift_piece]
      unfold phase
      ring
    · rw [if_neg he]
      refine sum_eq_zero fun j _ => ?_
      rw [Matrix.smul_apply, Matrix.smul_apply, evalOne_smul, io_mult_apply, if_neg he]
      simp [evalOne_zero]
  · rw [evalOne_sub, evalOne_scalar_matrix, evalOne_scalar_matrix]
    split_ifs <;> simp
end Formalism.FourierDecayAlt.P.MAx3.R
