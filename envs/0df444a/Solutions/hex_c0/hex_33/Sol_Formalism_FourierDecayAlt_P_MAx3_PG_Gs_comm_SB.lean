-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.PG.Gs_comm_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:47:16.892738+00:00
-- url     : https://prove2.me/submissions/0e61c7d1-9af0-4c7e-bd97-abebae1dccc6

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
import Theorems.hex_ad.hex_85.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDr
import Theorems.hex_94.hex_fa.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDri
import Theorems.hex_77.hex_2d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDrb
import Theorems.hex_20.hex_8c.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDrbi
import Theorems.hex_a8.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDr
import Theorems.hex_1b.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDri
import Theorems.hex_42.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDrb
import Theorems.hex_60.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDrbi
import Theorems.hex_96.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx3_H_sc_memDG
import Theorems.hex_26.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_kap_comm_DG
import Theorems.hex_5d.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_H_SS_comm_SC
import Theorems.hex_da.hex_42.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_i_21dbfdb81531
import Theorems.hex_bb.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_bi_3f357918d12e
import Theorems.hex_42.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDD
import Theorems.hex_03.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDbD
import Theorems.hex_6d.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_H_SSs_comm_SC
import Theorems.hex_fa.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_H_starSSn_eq
import Theorems.hex_b0.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_Gs_SC
import Theorems.hex_2f.hex_26.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_Gs_comm_cl
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTT hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.PG
theorem _root_.solution (s : ℝ) {b : A P (DQ P)} (hb : b ∈ I4.SB L) : Gs P s * b = b * Gs P s := by
  induction hb using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with (((hx | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Gs_comm_cl hTT hL hLaw s (memζi L)
      · exact Gs_comm_cl hTT hL hLaw s (memζbi L)
      · exact Gs_comm_cl hTT hL hLaw s (memDD L)
      · exact Gs_comm_cl hTT hL hLaw s (memDbD L)
    · exact (kap_comm_DG P f (sc_memDG P _)).symm
    · dsimp only
      rw [← mul_assoc, Gs_comm_cl hTT hL hLaw s (Subring.mul_mem _ (memDrb L) (memDri L)), mul_assoc,
        (SS_comm_SC P i (Gs_SC s)).symm, mul_assoc]
      simp only [mul_assoc]
    · dsimp only
      rw [starSSn_eq hL hLaw, ← mul_assoc, (SSs_comm_SC i (Gs_SC s)).symm, mul_assoc,
        Gs_comm_cl hTT hL hLaw s (Subring.mul_mem _ (memDr L) (memDrbi L)), mul_assoc]
      simp only [mul_assoc]
  | one => simp
  | mul x y _ _ h1 h2 => rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]
end Formalism.FourierDecayAlt.P.MAx3.PG
