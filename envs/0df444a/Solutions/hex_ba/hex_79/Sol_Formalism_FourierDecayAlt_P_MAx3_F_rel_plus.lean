-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.rel_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:23:51.286253+00:00
-- url     : https://prove2.me/submissions/70011bde-dc88-4c04-a937-1dd9465b34fb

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
import Theorems.hex_ee.hex_7a.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_neg
import Theorems.hex_08.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_sub
import Theorems.hex_3f.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_io
import Theorems.hex_70.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_smul
import Theorems.hex_a2.hex_17.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_ins
import Theorems.hex_b3.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_matrix_two_map
import Theorems.hex_8a.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_mat_mul
import Theorems.hex_a8.hex_7d.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_tz
import Theorems.hex_7d.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx3_F_rel_l
import Theorems.hex_0e.hex_6d.Thm_Formalism_FourierDecayAlt_P_MAx3_F_rel_DD
import Theorems.hex_56.hex_e6.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_scal1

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r N : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution {f : FrameData (Fin N) A} {f' : FrameData (Fin (N + 1)) A} (h : Rel f f') (a : Fin N) (Ya : ℂ) :
    Rel (f.plus L a Ya) (f'.plus L a.castSucc Ya) where
  F := by
    show ins a.castSucc _ * f'.F = embM (ins a _ * f.F)
    rw [embM_mul, embM_ins, embM_mat_mul, matrix_two_map, matrix_two_map, h.F, rel_l L h]
    simp only [embM_io, embM_zero, embM_one, embM_mul]
  Fi := by
    show f'.Fi * ins a.castSucc _ = embM (f.Fi * ins a _)
    rw [embM_mul, embM_ins, embM_mat_mul, matrix_two_map, matrix_two_map, h.Fi, rel_l L h]
    simp only [embM_io, embM_zero, embM_one, embM_neg]
  x Y := by
    show f'.x Y * ins a.castSucc _ = embM (f.x Y * ins a _)
    rw [embM_mul, embM_ins, matrix_two_map, h.x]
    simp only [embM_zero, embM_one, embM_scal1]
  xi Y := by
    show f'.xi Y * ins a.castSucc _ = embM (f.xi Y * ins a _)
    rw [embM_mul, embM_ins, matrix_two_map, h.xi]
    simp only [embM_zero, embM_one, embM_scal1]
  c := by
    show f'.c * ins a.castSucc _ = embM (f.c * ins a _)
    rw [embM_mul, embM_ins, matrix_two_map, h.c, h.q, h.xi, h.x]
    simp only [embM_zero, embM_smul]
  ci := by
    show f'.ci * ins a.castSucc _ = embM (f.ci * ins a _)
    rw [embM_mul, embM_ins, matrix_two_map, h.ci, h.q, h.xi, h.x]
    simp only [embM_zero, embM_smul]
  ee Y := by
    show ins a.castSucc _ = embM (ins a _)
    rw [embM_ins, matrix_two_map]
    simp only [embM_zero, embM_add, embM_sub, embM_neg, embM_mul, embM_smul, embM_one, embM_tz, rel_DD h, h.ee,
      h.x, h.xi]
  q := by
    show (fun Y => f'.q Y * _) = fun Y => f.q Y * _
    rw [h.q]
  N := by show f'.N + 1 = f.N + 1; rw [h.N]
  inv := by show f'.inv ∩ _ = f.inv ∩ _; rw [h.inv]
  reg := by show f'.reg ∩ _ = f.reg ∩ _; rw [h.reg]
end Formalism.FourierDecayAlt.P.MAx3.F
