-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.phR_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:56:11.386173+00:00
-- url     : https://prove2.me/submissions/01fbf899-0d10-4b00-a9f0-087beb623a68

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (L : ℝ) (hL : 2 ≤ L) : ∀ (v : List (Letter ℂ S)) (e : Ix S) (Y : ℝ),
    (∀ a ∈ v, L ≤ Y - a.pt.re) → 1 ≤ phR v e Y ∧ phR v e Y ≤ (1 + 2 / L) ^ v.length
  | [], e, Y, _ => by simp [phR]
  | a :: v, e, Y, h => by
    have ih := solution L hL v e Y (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    have hf : 1 ≤ (if e a.intersection_update_fsHerm_neg_one = 0 then (Y - a.pt.re) / (Y - a.pt.re - 1) else 1) ∧
        (if e a.intersection_update_fsHerm_neg_one = 0 then (Y - a.pt.re) / (Y - a.pt.re - 1) else 1) ≤ 1 + 2 / L := by
      by_cases he : e a.intersection_update_fsHerm_neg_one = 0
      · simp only [he, if_true]
        have h1 : 0 < Y - a.pt.re - 1 := by linarith
        constructor
        · rw [le_div_iff₀ h1]; linarith
        · rw [div_le_iff₀ h1]
          have h2 : 2 / L * (Y - a.pt.re - 1) ≥ 1 := by
            rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
          nlinarith
      · simp only [he, if_false]
        constructor
        · exact le_refl _
        · have : 0 ≤ 2 / L := by positivity
          linarith
    have hpos : (0 : ℝ) ≤ 1 + 2 / L := by positivity
    simp only [phR, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    constructor
    · nlinarith [ih.1, hf.1]
    · rw [pow_succ']
      exact mul_le_mul hf.2 ih.2 (by linarith [ih.1]) hpos
end Formalism.FourierDecayAlt.P.MAx3.R
