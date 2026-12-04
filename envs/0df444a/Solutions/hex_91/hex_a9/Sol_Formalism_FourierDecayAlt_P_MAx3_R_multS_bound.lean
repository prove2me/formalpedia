-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.multS_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:58:52.991515+00:00
-- url     : https://prove2.me/submissions/10c4bb67-53c5-48a6-96a0-b71cc573f750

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution {S : Type} [Fintype S] [DecidableEq S] (L : ℝ) (hL : 0 < L) (p : ℂ) (hp : p.im = 0)
    (e : Ix S) : ∀ (u : List (Letter ℂ S)), (∀ b ∈ u, b.pt.im = 0 ∧ L ≤ b.pt.re - p.re) →
    ‖multS u p e‖ ≤ (1 + 1 / L) ^ u.length
  | [], _ => by simp [multS]
  | b :: u, h => by
    have ih := solution L hL p hp e u fun c hc => h c (List.mem_cons_of_mem _ hc)
    obtain ⟨hb1, hb2⟩ := h b List.mem_cons_self
    unfold multS at ih ⊢
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    refine mul_le_mul ?_ ih (norm_nonneg _) (by positivity)
    have hd : b.pt - p = (((b.pt.re - p.re) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hb1, hp]
    rw [hd]
    have hpos : 0 < b.pt.re - p.re := by linarith
    calc ‖1 + sg (e b.intersection_update_fsHerm_neg_one) / (((b.pt.re - p.re) : ℝ) : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖sg (e b.intersection_update_fsHerm_neg_one) / (((b.pt.re - p.re) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ 1 + 1 / L := by
          rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
          have : ‖sg (e b.intersection_update_fsHerm_neg_one)‖ = 1 := by unfold sg; split_ifs <;> simp
          rw [this]
          have := one_div_le_one_div_of_le hL hb2
          linarith
end Formalism.FourierDecayAlt.P.MAx3.R
