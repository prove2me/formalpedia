-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.G.ev_GQ_cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:10:40.353971+00:00
-- url     : https://prove2.me/submissions/fe71995b-47b5-4dba-82aa-cb26a6e751af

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
import Theorems.hex_25.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx3_G_GQ_eq
import Theorems.hex_6c.hex_13.Thm_Formalism_FourierDecayAlt_P_MAx3_G_euler_mul
import Theorems.hex_98.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx3_G_ev_prod_gen
import Theorems.hex_85.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx3_G_ev_cc
import Theorems.hex_a2.hex_dd.Thm_Formalism_FourierDecayAlt_P_MAx1_euler_gamma_vanish
import Theorems.hex_4b.hex_72.Thm_Formalism_FourierDecayAlt_P_MAx1_vc_vcb
import Theorems.hex_5c.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx1_vcb_inj
import Theorems.hex_fb.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx1_vcb_vz
import Theorems.hex_11.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_vcb_vzb
import Theorems.hex_ef.hex_bc.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_gamma_vanish
import Theorems.hex_34.hex_b4.Thm_Formalism_FourierDecayAlt_P_Mx2_vc_vcb
import Theorems.hex_d2.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx2_vcb_inj
import Theorems.hex_52.hex_41.Thm_Formalism_FourierDecayAlt_P_Mx2_vcb_vz
import Theorems.hex_35.hex_df.Thm_Formalism_FourierDecayAlt_P_Mx2_vcb_vzb
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
variable {P} (hL : (DQ P).Laws P.TT)
include hL
namespace Formalism.FourierDecayAlt.P.MAx3.G
theorem _root_.solution (l : Fin P.r) : eulerQ (M.vcb l) (MAx2.Jet.GQ P) = MAx2.Jet.GQ P := by
  classical
  have hg : eulerQ (M.vcb l) (ggQ P.r P.TT) = 0 := MAx1.euler_gamma_vanish hL _ (MAx1.vcb_vz l) (MAx1.vcb_vzb l)
  have hc : (Finset.univ.filter fun m => M.vcb l = M.vc m ∨ M.vcb l = M.vcb m) = {l} := by
    ext m; simp [MAx1.vcb_inj, (MAx1.vc_vcb _ _).symm, eq_comm]
  rw [GQ_eq, euler_mul, ev_prod_gen hL (M.vcb l) (cc P) (fun m => M.vcb l = M.vc m ∨ M.vcb l = M.vcb m)
    (ev_cc hL _) Finset.univ, hg, hc, Finset.card_singleton]
  simp
end Formalism.FourierDecayAlt.P.MAx3.G
