-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.G.ev_prod_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:11:49.748824+00:00
-- url     : https://prove2.me/submissions/b5ff9035-b701-4685-ad47-048f3e67c4de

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
import Theorems.hex_6c.hex_13.Thm_Formalism_FourierDecayAlt_P_MAx3_G_euler_mul
import Theorems.hex_eb.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx3_G_euler_one
import Theorems.hex_9c.hex_90.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_one
import Theorems.hex_c1.hex_56.Thm_Formalism_FourierDecayAlt_P_Mx4_euler_one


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
theorem _root_.solution (v : M.Var P.r) (f : Fin P.r → SmQ P.r P.TT) (c : Fin P.r → Prop) [DecidablePred c]
    (h : ∀ m, eulerQ v (f m) = if c m then f m else 0) (s : Finset (Fin P.r)) :
    eulerQ v (∏ m ∈ s, f m) = (((s.filter c).card : ℕ) : ℂ) • ∏ m ∈ s, f m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [euler_one hL]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, euler_mul, ih, h a, Finset.filter_insert]
    by_cases hc : c a
    · rw [if_pos hc, if_pos hc, Finset.card_insert_of_notMem (fun h' => ha (Finset.mem_filter.1 h').1)]
      push_cast
      rw [add_smul, one_smul, mul_smul_comm]
      abel
    · rw [if_neg hc, if_neg hc, zero_mul, zero_add, mul_smul_comm]
end Formalism.FourierDecayAlt.P.MAx3.G
