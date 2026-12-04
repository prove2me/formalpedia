-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Z.star_more
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:20:02.610297+00:00
-- url     : https://prove2.me/submissions/895afdc4-d23d-40dc-a6ba-f76a1aa1853c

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
import Theorems.hex_28.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cl_comm
import Theorems.hex_a8.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDr
import Theorems.hex_1b.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDri
import Theorems.hex_42.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDrb
import Theorems.hex_60.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDrbi
import Theorems.hex_fe.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_cl_comm
import Theorems.hex_d2.hex_72.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem__d94a43a2c343
import Theorems.hex_da.hex_42.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_i_21dbfdb81531
import Theorems.hex_03.hex_cd.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_b_a8f12abf5748
import Theorems.hex_bb.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_bi_3f357918d12e
import Theorems.hex_07.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx3_H_star_Dri
import Theorems.hex_31.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx3_Q_star_all
import Theorems.hex_57.hex_fd.Thm_Formalism_FourierDecayAlt_P_MAx3_Q_star_Dr
import Theorems.hex_a8.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx1_starGens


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.Z
theorem _root_.solution : star L.ζi = L.ζbi ∧ star L.ζbi = L.ζi ∧ star L.Di = L.Dbi ∧ star L.Dbi = L.Di ∧
    star L.D = L.Db ∧ star L.Db = L.D := by
  have : Fact ((DQ P).Laws P.TT) := ⟨hLaw⟩
  have hs := Formalism.FourierDecayAlt.P.MAx1.starGens P (DQ P)
  have hL' := hL
  obtain ⟨-, -, -, -, -, -, hz, hzi, hzb, hzbi, -⟩ := hL'
  have h1 : star L.ζi = L.ζbi := by rw [hzi, hzbi]; exact hs.2.2.1
  have h2 : star L.ζbi = L.ζi := by rw [← h1, star_star]
  have hDr := Q.star_Dr hL hLaw
  have hDri := H.star_Dri hL hLaw
  have hDrb : star L.Drb = L.Dr := by rw [← hDr, star_star]
  have hDrbi : star L.Drbi = L.Dri := by rw [← hDri, star_star]
  obtain ⟨-, -, -, -, -, hzs, hzbs, -⟩ := Q.star_all hL hLaw
  have c1 := cl_comm L (memDri L) (memζi L)
  have c2 := cl_comm L (memDrbi L) (memζbi L)
  have c3 := cl_comm L (memζb L) (memDrb L)
  have c4 := cl_comm L (memζ L) (memDr L)
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · unfold LevelData.Di LevelData.Dbi; rw [star_mul, hDri, h1, c2]
  · unfold LevelData.Di LevelData.Dbi; rw [star_mul, hDrbi, h2, c1]
  · unfold LevelData.D LevelData.Db; rw [star_mul, hzs, hDr, c3]
  · unfold LevelData.D LevelData.Db; rw [star_mul, hzbs, hDrb, c4]
end Formalism.FourierDecayAlt.P.MAx3.Z
