-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.PG.chiJ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:15:51.73882+00:00
-- url     : https://prove2.me/submissions/d57ca04b-d8ff-4185-8a69-56f0b0dd96c4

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
import Theorems.hex_a7.hex_e5.Thm_Formalism_FourierDecayAlt_P_MAx3_G_toSm_of_mem
import Theorems.hex_7e.hex_0d.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_smoothLog_chi
import Theorems.hex_3f.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_log_derivative_zero
import Theorems.hex_cf.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_mul
import Theorems.hex_ca.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_ev_Phi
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.MAx3.PG
theorem _root_.solution (j : M.Ty P → SmQ P.r P.TT) (c : LE.Cut) (ε : ℝ) :
    chiJ P j c ε = fun π => MAx2.Jet.Phi P (chi c ε) 0 * j π := by
  funext π
  have hm : (fun q : Qp P.r P.TT => (c.sc ε 1 (Gq P q) : ℂ) * (j π).1 q) ∈ smSub P.r P.TT := by
    have h := (MAx2.Jet.Phi P (chi c ε) 0 * j π).2
    have e : ((MAx2.Jet.Phi P (chi c ε) 0 * j π : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) =
        fun q => (c.sc ε 1 (Gq P q) : ℂ) * (j π).1 q := by
      funext q
      show evQ P (MAx2.Jet.Phi P (chi c ε) 0 * j π) q = _
      rw [MAx2.Jet.evQ_mul, MAx2.Jet.ev_Phi P (smoothLog_chi c ε), log_derivative_zero _ _ (Gq_pos P q)]
      rfl
    rw [← e]; exact h
  show toSm P _ = _
  rw [G.toSm_of_mem P hm]
  apply Subtype.ext
  funext q
  show (c.sc ε 1 (Gq P q) : ℂ) * (j π).1 q = evQ P (MAx2.Jet.Phi P (chi c ε) 0 * j π) q
  rw [MAx2.Jet.evQ_mul, MAx2.Jet.ev_Phi P (smoothLog_chi c ε), log_derivative_zero _ _ (Gq_pos P q)]
  rfl
end Formalism.FourierDecayAlt.P.MAx3.PG
