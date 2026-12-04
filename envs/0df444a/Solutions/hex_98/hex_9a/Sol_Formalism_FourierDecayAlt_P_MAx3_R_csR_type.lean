-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.csR_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:36:40.828161+00:00
-- url     : https://prove2.me/submissions/63ec1982-691a-4ea6-b60c-3ffa86076062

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
import Theorems.hex_c7.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_ne
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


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
theorem _root_.solution (x0s x0t q0R : ℝ → ℝ) (μ : Letter ℂ S → ℝ) : ∀ (v : List (Letter ℂ S)) (e : Ix S),
    v.Pairwise (fun b c => 2 < |b.pt.re - c.pt.re|) →
    (∀ b ∈ v, (e b.intersection_update_fsHerm_neg_one = 0 → x0t (b.pt.re + 1) = x0s (b.pt.re + 1) * μ b ∧ x0s (b.pt.re + 1) ≠ 0) ∧
      (e b.intersection_update_fsHerm_neg_one ≠ 0 → x0t b.pt.re * μ b = x0s b.pt.re) ∧ μ b ≠ 0) →
    csR x0t q0R v e * (v.map μ).prod = csR x0s q0R v e
  | [], e, _, _ => by simp [csR]
  | b :: v, e, hp, h => by
    rw [List.pairwise_cons] at hp
    have hv : ∀ c ∈ v, (e c.intersection_update_fsHerm_neg_one = 0 → x0t (c.pt.re + 1) = x0s (c.pt.re + 1) * μ c ∧ x0s (c.pt.re + 1) ≠ 0) ∧
        (e c.intersection_update_fsHerm_neg_one ≠ 0 → x0t c.pt.re * μ c = x0s c.pt.re) ∧ μ c ≠ 0 := fun c hc => h c (List.mem_cons_of_mem _ hc)
    have ih := solution x0s x0t q0R μ v e hp.2 hv
    obtain ⟨hb1, hb2, hb3⟩ := h b List.mem_cons_self
    simp only [csR, List.map_cons, List.prod_cons]
    rw [show csR x0t q0R v e * (if e b.intersection_update_fsHerm_neg_one = 0 then qwR q0R v b.pt.re / xsR x0t v e (b.pt.re + 1)
        else xsR x0t v e b.pt.re) * (μ b * (List.map μ v).prod) =
        (csR x0t q0R v e * (List.map μ v).prod) * ((if e b.intersection_update_fsHerm_neg_one = 0 then qwR q0R v b.pt.re / xsR x0t v e (b.pt.re + 1)
        else xsR x0t v e b.pt.re) * μ b) by ring, ih]
    congr 1
    by_cases he : e b.intersection_update_fsHerm_neg_one = 0
    · simp only [he, if_true, xsR]
      obtain ⟨e1, e2⟩ := hb1 he
      have e3 : phR v e (b.pt.re + 1) ≠ 0 := phR_ne b v hp.1 e 1 (by norm_num)
      rw [e1]
      field_simp
    · simp only [he, if_false, xsR]
      rw [← hb2 he]; ring
end Formalism.FourierDecayAlt.P.MAx3.R
