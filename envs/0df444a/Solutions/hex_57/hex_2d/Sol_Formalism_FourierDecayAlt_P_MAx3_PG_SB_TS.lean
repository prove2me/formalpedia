-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.PG.SB_TS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:47:19.002155+00:00
-- url     : https://prove2.me/submissions/fad426a5-96a5-452f-8d8d-2b7b69e8ca48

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
import Theorems.hex_27.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx3_F_kap_mem
import Theorems.hex_fa.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_H_starSSn_eq
import Theorems.hex_c8.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_starSS_mem
import Theorems.hex_ff.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_DTS
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_2a.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_SS_mem
import Theorems.hex_fd.hex_d5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_mem
import Theorems.hex_b8.hex_e9.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_Dr_mem
import Theorems.hex_bf.hex_4a.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_SS_mem
import Theorems.hex_85.hex_36.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_kap_mem
import Theorems.hex_dc.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_lev_mem
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_85.hex_bd.Thm_Formalism_FourierDecayAlt_P_Mx8_SS_mem
import Theorems.hex_c0.hex_4f.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_mem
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
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL
include hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.PG
theorem _root_.solution {b : A P (DQ P)} (hb : b ∈ I4.SB L) : b ∈ MAx2.Jet.TS P := by
  obtain ⟨-, -, -, -, -, -, hz, hzi, hzb, hzbi, -⟩ := MAx2.Jet.lev_mem P hL
  obtain ⟨d1, d2, d3, d4⟩ := MAx2.Jet.Dr_mem P hL
  obtain ⟨D1, D2, D3, D4⟩ := DTS hL hLaw
  induction hb using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with (((hx | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hzi
      · exact hzbi
      · exact mul_mem D1 D4
      · exact mul_mem D3 D2
    · exact MAx2.Jet.kap_mem P f
    · exact mul_mem (mul_mem d2 d3) (MAx2.Jet.SS_mem P i)
    · dsimp only
      rw [starSSn_eq hL hLaw]
      exact mul_mem (starSS_mem hL i) (mul_mem d1 d4)
  | one => exact Subalgebra.one_mem _
  | mul x y _ _ h1 h2 => exact mul_mem h1 h2
end Formalism.FourierDecayAlt.P.MAx3.PG
