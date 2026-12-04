-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.PG.lhs_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:06:27.95667+00:00
-- url     : https://prove2.me/submissions/2155e4e4-1f64-4e85-b4e9-b68e40387ce1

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
import Theorems.hex_48.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_d_g_sum
import Theorems.hex_b6.hex_b8.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_act_dg
import Theorems.hex_56.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_inner_real_of_pointwise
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G Formalism.FourierDecayAlt.Wd
  Formalism.FourierDecayAlt.Fr MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.PG
theorem _root_.solution {n : ℕ} (cs0 : Ix (Fin n) → M.Ty P → ℂ) (hcs : ∀ e π, (cs0 e π).im = 0)
    (g : Ix (Fin n) → A P (DQ P)) (f : M.Ty P → SmQ P.r P.TT) (e : Ix (Fin n)) (π : M.Ty P) :
    ip0 (actA P (∑ e', ((wt L : SlopeTestRemainingChoices (Fin n) (A P (DQ P))) ^ n *
        Matrix.diagonal (fun e => kap P (DQ P) (cs0 e))) e e' * g e') f π) (actA P (g e) f π) =
      ((∫ q, Wq P q ^ n * (cs0 e π).re * ‖evQ P (actA P (g e) f π) q‖ ^ 2 ∂mu0 P.r P.TT : ℝ) : ℂ) := by
  rw [d_g_sum hTTp hL hLaw cs0 g e]
  refine inner_real_of_pointwise _ _ _ fun q => ?_
  rw [act_dg hTTp hL hLaw, mul_assoc, Complex.mul_conj, ← Complex.ofReal_pow]
  have hc : cs0 e π = ((cs0 e π).re : ℂ) := Complex.ext (by simp) (by simp [hcs e π])
  rw [hc, Complex.normSq_eq_norm_sq]
  push_cast
  simp only [Complex.ofReal_re]
end Formalism.FourierDecayAlt.P.MAx3.PG
