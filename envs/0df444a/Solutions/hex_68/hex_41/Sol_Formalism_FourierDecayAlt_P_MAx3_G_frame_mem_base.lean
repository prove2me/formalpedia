-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.G.frame_mem_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:10:33.86424+00:00
-- url     : https://prove2.me/submissions/93d20b5a-498a-4f28-98cc-3f6474613f85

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
import Theorems.hex_14.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_G_function_mem_base
import Theorems.hex_0f.hex_93.Thm_Formalism_FourierDecayAlt_P_MAx3_G_scalar_mem_base
import Theorems.hex_24.hex_24.Thm_Formalism_FourierDecayAlt_P_MAx3_G_kappa_mem_base
import Theorems.hex_8f.hex_80.Thm_Formalism_FourierDecayAlt_P_MAx3_G_shift_matrix_mem_base
import Theorems.hex_61.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx3_G_scalar_embed_mem_base
import Theorems.hex_7d.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx3_G_insert_two_mem_base
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt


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
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.G
theorem _root_.solution (l : ℕ) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) :
    ∀ w : List (Letter ℂ S), (∀ Y, (ofWord L (startM P (DQ P) l) w).ee Y ∈ BlockMatrixAlgebra P S) ∧
      (∀ Y, (ofWord L (startM P (DQ P) l) w).x Y ∈ BlockMatrixAlgebra P S) ∧ (∀ Y, (ofWord L (startM P (DQ P) l) w).xi Y ∈ BlockMatrixAlgebra P S)
  | [] => by
    refine ⟨fun Y => scalar_embed_mem_base P ?_, fun Y => scalar_embed_mem_base P (kappa_mem_base P _), fun Y => scalar_embed_mem_base P (kappa_mem_base P _)⟩
    show eeA P (DQ P) Y ∈ BaseMatrixAlgebra P
    exact mul_mem (mul_mem (scalar_mem_base P (function_mem_base P _ _)) (scalar_mem_base P (function_mem_base P _ _)))
      (Subalgebra.sum_mem _ fun j _ => mul_mem (kappa_mem_base P _) (shift_matrix_mem_base P j))
  | lt :: w => by
    obtain ⟨he, hx, hxi⟩ := solution l hL w
    have hzbi : L.ζbi ∈ BaseMatrixAlgebra P := by rw [hL.2.2.2.2.2.2.2.2.2.1]; exact scalar_mem_base P (function_mem_base P _ _)
    have htz : (tz L : SlopeTestRemainingChoices S (A P (DQ P))) ∈ BlockMatrixAlgebra P S := scalar_embed_mem_base P (Subalgebra.smul_mem _ hzbi _)
    have hDD : ∀ Y Ya, (ofWord L (startM P (DQ P) l) w).DD Y Ya ∈ BlockMatrixAlgebra P S := fun Y Ya =>
      Subalgebra.smul_mem _ (sub_mem (he Y) (he Ya)) _
    have h1 : (1 : SlopeTestRemainingChoices S (A P (DQ P))) ∈ BlockMatrixAlgebra P S := Subalgebra.one_mem _
    have h0 : (0 : SlopeTestRemainingChoices S (A P (DQ P))) ∈ BlockMatrixAlgebra P S := Subalgebra.zero_mem _
    simp only [ofWord]
    split_ifs
    · refine ⟨fun Y => ?_, fun Y => ?_, fun Y => ?_⟩
      · exact insert_two_mem_base P _ _ _ _ _ (add_mem (sub_mem (he Y) (hDD Y _)) htz) (neg_mem (Subalgebra.smul_mem _ h1 _)) h0
          (mul_mem (mul_mem (hxi _) (he Y)) (hx _))
      · exact mul_mem (hx Y) (insert_two_mem_base P _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
      · exact mul_mem (hxi Y) (insert_two_mem_base P _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
    · refine ⟨fun Y => ?_, fun Y => ?_, fun Y => ?_⟩
      · exact insert_two_mem_base P _ _ _ _ _ (he Y) h0 (neg_mem (Subalgebra.smul_mem _ (mul_mem (hxi _) (hxi _)) _))
          (add_mem (sub_mem (mul_mem (mul_mem (hxi _) (he Y)) (hx _)) (hDD Y _)) htz)
      · exact mul_mem (hx Y) (insert_two_mem_base P _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
      · exact mul_mem (hxi Y) (insert_two_mem_base P _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
end Formalism.FourierDecayAlt.P.MAx3.G
