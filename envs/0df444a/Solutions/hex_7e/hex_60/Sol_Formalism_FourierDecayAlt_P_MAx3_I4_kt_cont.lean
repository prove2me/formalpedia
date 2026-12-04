-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.kt_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:46:24.359239+00:00
-- url     : https://prove2.me/submissions/11a1f95d-b37c-4354-996a-d72b1a3d68ef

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
import Theorems.hex_47.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_R_xs_real
import Theorems.hex_b2.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_mem
import Theorems.hex_10.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_real
import Theorems.hex_9e.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_R_coordinate_real
import Theorems.hex_33.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_phR_cont
import Theorems.hex_ee.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_sx_cont
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_60.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_coordinate_real
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_85.hex_92.Thm_Formalism_FourierDecayAlt_P_Mx8_coordinate_real
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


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
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (l : ℕ) (w : List ℝ) (π : M.Ty P) (e : Ix (Fin (w.length + 1))) (Y : ℝ)
    (h : ∀ p ∈ w, Y - p - 1 ≠ 0) :
    ContinuousAt (fun Z : ℝ => (cs (M.x0 P l π) (M.qC P) (MAx3.R.tl w) e *
      xs (M.x0 P l π) (MAx3.R.tl w) e (Z : ℂ)).re) Y := by
  have e1 : (fun Z : ℝ => (cs (M.x0 P l π) (M.qC P) (MAx3.R.tl w) e * xs (M.x0 P l π) (MAx3.R.tl w) e (Z : ℂ)).re) =
      fun Z : ℝ => (cs (M.x0 P l π) (M.qC P) (MAx3.R.tl w) e *
        ((MAx3.R.sx P l π Z : ℝ) : ℂ) * ((MAx3.R.phR (MAx3.R.tl w) e Z : ℝ) : ℂ)).re := by
    funext Z
    rw [MAx3.R.xs_real _ _ (MAx3.R.tl_real w), MAx3.R.coordinate_real, mul_assoc]
  rw [e1]
  refine Complex.continuous_re.continuousAt.comp ?_
  refine ContinuousAt.mul (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
    (sx_cont l π).continuousAt)) (Complex.continuous_ofReal.continuousAt.comp (phR_cont _ e Y fun a ha => ?_))
  obtain ⟨p, hp, hpe⟩ := MAx3.R.tl_mem w ha
  rw [hpe, Complex.ofReal_re]; exact h p hp
end Formalism.FourierDecayAlt.P.MAx3.I4
