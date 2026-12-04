-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.normal_form_two_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:35:26.28486+00:00
-- url     : https://prove2.me/submissions/65ec1547-9970-484d-a2bf-35e8ceb53a81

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
import Theorems.hex_e0.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx3_G_evQ_add
import Theorems.hex_db.hex_c4.Thm_Formalism_FourierDecayAlt_P_MAx3_G_evQ_zero
import Theorems.hex_ba.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_zero
import Theorems.hex_29.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_actA_zero
import Theorems.hex_b7.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Dabs_pos
import Theorems.hex_c0.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_actA_smul
import Theorems.hex_54.hex_4a.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_I4_evQ_smul__95552228623b
import Theorems.hex_f4.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_sumT_nonneg
import Theorems.hex_91.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_NFB_term
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_34.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_add
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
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
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
variable (hTTp : 0 < P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (j : M.Ty P → SmQ P.r P.TT) {d ℓ : ℕ} {x : A P (DQ P)} (hx : x ∈ NormalFormTwo L (SB L) d ℓ) :
    NFB L j d ℓ x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, i, i', H, h1, h2, h3, rfl⟩ := hx
    exact NFB_term hTTp hL hLaw j hb h1 h2 h3
  | zero =>
    refine ⟨0, [], le_rfl, by simp, fun π q => ?_⟩
    have : actA P (0 : A P (DQ P)) j π = 0 := by rw [actA_zero]; rfl
    rw [this, G.evQ_zero]; simp
  | add x y _ _ h1 h2 =>
    obtain ⟨C1, T1, hC1, hT1, b1⟩ := h1
    obtain ⟨C2, T2, hC2, hT2, b2⟩ := h2
    refine ⟨C1 + C2, T1 ++ T2, by positivity, fun t ht => ?_, fun π q => ?_⟩
    · rcases List.mem_append.1 ht with ht | ht; exacts [hT1 t ht, hT2 t ht]
    · rw [MAx2.R2.act_add, G.evQ_add, List.map_append, List.sum_append]
      have s1 := sumT_nonneg j T1 q
      have s2 := sumT_nonneg j T2 q
      have hDp := pow_nonneg (Dabs_pos hTTp.le q).le d
      calc ‖evQ P (actA P x j π) q + evQ P (actA P y j π) q‖ * Dabs q ^ d
          ≤ (‖evQ P (actA P x j π) q‖ + ‖evQ P (actA P y j π) q‖) * Dabs q ^ d :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) hDp
        _ ≤ C1 * (T1.map fun t => ‖evQ P (actA P t.1.prod j t.2) q‖).sum +
            C2 * (T2.map fun t => ‖evQ P (actA P t.1.prod j t.2) q‖).sum := by
            rw [add_mul]; exact add_le_add (b1 π q) (b2 π q)
        _ ≤ _ := by nlinarith
  | smul c x _ h =>
    obtain ⟨C, T, hC, hT, b⟩ := h
    refine ⟨‖c‖ * C, T, by positivity, hT, fun π q => ?_⟩
    rw [actA_smul, evQ_smul', norm_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (b π q) (norm_nonneg c)
end Formalism.FourierDecayAlt.P.MAx3.I4
