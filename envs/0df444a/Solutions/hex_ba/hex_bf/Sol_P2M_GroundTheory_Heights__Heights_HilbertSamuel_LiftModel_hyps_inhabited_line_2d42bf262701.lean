-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_hyps_inhabited_line_2d42bf262701
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:00.051635+00:00
-- url     : https://prove2.me/submissions/7ffcce81-16be-4d3d-9a2e-1cf82e731e3b

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
import Theorems.hex_c2.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_line_8a9ebf7c02bb
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_73.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeBig_hyps_inhabited_0affb022c1ea
import Theorems.hex_bd.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_hyps_inhabited_074ab87ca4e0
import Theorems.hex_04.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeNefDual_hyps_inhabited_938f8da89d2d
import Theorems.hex_45.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_hyps_inhabited_e70f11b88089
import Theorems.hex_a5.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_hyps_inhabited_cfae0a9e8c8c
import Theorems.hex_d6.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_hyps_inhabited_b8268b5cfc30
import Theorems.hex_ca.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G2_hyps_inhabited_cbe3fa4e12d4
import Theorems.hex_c3.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G3_hyps_inhabited_10a19a3e5ad2
import Theorems.hex_2d.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G4_hyps_inhabited_1c0650eb06ad
import Theorems.hex_27.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_hyps_inhabited_c87b2d521eb6
import Theorems.hex_09.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G6_hyps_inhabited_1bacb99301ab
import Theorems.hex_14.hex_80.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G7_hyps_inhabited_eb35e2c96d2b
import Theorems.hex_b5.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralClosureFinite_hyps_inhabited_2ca11eea7d34
import Theorems.hex_b3.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_hyps_inhabited_966ea9e09913
import Theorems.hex_f0.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Lift_hyps_inhabited_9cee3add2736
import Theorems.hex_1d.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_hyps_inhabited_0e2709b5a144
import Theorems.hex_e4.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Perturb_hyps_inhabited_232e85367ffd
import Theorems.hex_5b.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mCoordIdeal_y_e947815fd601
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_1a.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_hyps_inhabited_05ffa2a3b499
import Theorems.hex_f7.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_hyps_inhabited_79ba9f429860
import Theorems.hex_50.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SlopeLowerBound_hyps_inhabited_2a3f679d2a0a
import Theorems.hex_13.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SuccessiveMinimaDual_hyps_inhabited_5404f1ffcb31
import Theorems.hex_c0.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SuccessiveMinimaSpan_hyps_inhabited_e608624f7450
import Theorems.hex_f9.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TheoremHSMBlock_hyps_inhabited_42bb31a56a60
import Theorems.hex_08.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TheoremHSM_hyps_inhabited_95d31d145afa
import Theorems.hex_c0.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_Inter_DegreeGeneric_hyps_inhabited_36d80aab7c4b
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace LiftModel
theorem _root_.solution :
    IsArithVar (mCoordIdeal (ι := GlobalTheory (Fin 2)) ProjLine.y) (1 + 1) ∧ Birational (ι := GlobalTheory (Fin 2)) ProjLine.y ∧
      KH.AmpleV ℚ (KH.genIdeal (ι := GlobalTheory (Fin 2)) ProjLine.y) (fun _ => 1) ∧
      (∃ c : ℕ, 1 ≤ c ∧
        KH.AmpleV ℚ (KH.genIdeal (ι := GlobalTheory (Fin 2)) ProjLine.y) (c • (fun _ => (1 : ℤ)) - fun _ => 1)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → KH.AmpleV (ZMod ℓ) (fibreIdeal (ι := GlobalTheory (Fin 2)) ℓ ProjLine.y) (fun _ => 1) := by
  have hP : mCoordIdeal (ι := GlobalTheory (Fin 2)) ProjLine.y = ⊥ := ProjLine.mCoordIdeal_y
  refine ⟨Lift.hyps_inhabited.1, Lift.hyps_inhabited.2.1, ?_, ⟨2, by norm_num, ?_⟩, fun ℓ _ => ?_⟩
  · rw [KH.genIdeal, hP, Ideal.map_bot]
    exact ampleV_line ℚ
  · have h2 : (2 • (fun _ => (1 : ℤ)) - fun _ => 1 : Unit → ℤ) = fun _ => 1 := by
      funext
      simp
    rw [h2, KH.genIdeal, hP, Ideal.map_bot]
    exact ampleV_line ℚ
  · rw [fibreIdeal, hP, Ideal.map_bot]
    exact ampleV_line (ZMod ℓ)
end LiftModel
end GroundTheory.Heights₂.Heights.HilbertSamuel
