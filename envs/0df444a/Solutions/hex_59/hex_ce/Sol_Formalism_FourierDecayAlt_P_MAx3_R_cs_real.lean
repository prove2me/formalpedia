-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.cs_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:14:48.453148+00:00
-- url     : https://prove2.me/submissions/8e61d1d9-3115-4f1f-978f-9bc9f4fa148d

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
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cs_real
import Theorems.hex_a7.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx3_R_pt_eq
import Theorems.hex_47.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_R_xs_real
import Theorems.hex_42.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qw_real
import Theorems.hex_6d.hex_9e.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ofReal_add_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (x0 q0 : ℂ → ℂ) (x0R q0R : ℝ → ℝ) (hx : ∀ Z : ℝ, x0 (Z : ℂ) = ((x0R Z : ℝ) : ℂ))
    (hq : ∀ Z : ℝ, q0 (Z : ℂ) = ((q0R Z : ℝ) : ℂ)) :
    ∀ (v : List (Letter ℂ S)), (∀ a ∈ v, a.plus = true ∧ a.pt.im = 0) →
      ∀ e : Ix S, cs x0 q0 v e = ((csR x0R q0R v e : ℝ) : ℂ)
  | [], _, e => by simp [cs, csR]
  | b :: v, h, e => by
    have hb := h b List.mem_cons_self
    have hv : ∀ a ∈ v, a.plus = true ∧ a.pt.im = 0 := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have ih := solution x0 q0 x0R q0R hx hq v hv e
    have hp := pt_eq hb.2
    simp only [cs, csR, hb.1, if_true, ih]
    rw [hp, ofReal_add_one, qw_real _ _ hv, xs_real _ _ hv, xs_real _ _ hv, hx, hx, hq]
    simp only [Complex.ofReal_re, xsR, qwR]
    split_ifs <;> push_cast <;> ring
end Formalism.FourierDecayAlt.P.MAx3.R
