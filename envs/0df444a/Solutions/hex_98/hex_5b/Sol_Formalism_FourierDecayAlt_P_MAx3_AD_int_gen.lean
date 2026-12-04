-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.int_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:23:26.056151+00:00
-- url     : https://prove2.me/submissions/75fa743f-a44f-44b4-99e0-19b98f587e78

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
import Theorems.hex_b5.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx3_evQ_cont
import Theorems.hex_30.hex_b3.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ld_zero
import Theorems.hex_bb.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ev_gen
import Theorems.hex_7d.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sq_bound
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L MeasureTheory
open ComplexConjugate
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {m : ℕ} (hD : JDecay P L j m) {φ : ℝ → ℝ} (hφ : admitted φ) {b : A P (DQ P)} {C : ℝ} (hb : I4.PW b C)
    {v W : List (A P (DQ P))} (hv : ∀ a ∈ v, a ∈ hatSet P L) (hW : ∀ a ∈ W, a ∈ hatSet P L)
    (hvl : v.length ≤ m) (hWl : W.length ≤ m) (π : M.Ty P) :
    Integrable (fun q => evQ P (actA P (Ph P φ * b * v.prod) j π) q * conj (evQ P (actA P W.prod j π) q))
      (mu0 P.r P.TT) := by
  obtain ⟨Mx, hM, e⟩ := ev_gen (j := j) hφ.1 hb
  obtain ⟨Cφ, hCφ⟩ := hφ.2.2 0
  have hC0 : 0 ≤ C := hb.1
  have hg : Integrable (fun q => |Cφ| * C * ∑ π', (‖evQ P (actA P v.prod j π') q‖ ^ 2 +
      ‖evQ P (actA P W.prod j π) q‖ ^ 2)) (mu0 P.r P.TT) :=
    (integrable_finset_sum _ fun π' _ => (hD v hvl hv π').add (hD W hWl hW π)).const_mul _
  refine hg.mono' (((MAx3.evQ_cont P _).mul (Complex.continuous_conj.comp (MAx3.evQ_cont P _))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q => ?_)
  have h1 : |φ (Gq P q)| ≤ |Cφ| := by
    have := hCφ _ (Gq_pos P q); rw [ld_zero (Gq_pos P q)] at this; exact this.trans (le_abs_self _)
  have h2 : ‖∑ π', Mx q π π' * evQ P (actA P v.prod j π') q‖ ≤ ∑ π', C * ‖evQ P (actA P v.prod j π') q‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun π' _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM q π π') (norm_nonneg _))
  rw [e v q π, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  calc |φ (Gq P q)| * ‖∑ π', Mx q π π' * evQ P (actA P v.prod j π') q‖ * ‖evQ P (actA P W.prod j π) q‖
      ≤ |Cφ| * (∑ π', C * ‖evQ P (actA P v.prod j π') q‖) * ‖evQ P (actA P W.prod j π) q‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _)
    _ = |Cφ| * C * ∑ π', ‖evQ P (actA P v.prod j π') q‖ * ‖evQ P (actA P W.prod j π) q‖ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ |Cφ| * C * ∑ π', (‖evQ P (actA P v.prod j π') q‖ ^ 2 + ‖evQ P (actA P W.prod j π) q‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π' _ => sq_bound _ _)
          (mul_nonneg (abs_nonneg _) hC0)
end Formalism.FourierDecayAlt.P.MAx3.AD
