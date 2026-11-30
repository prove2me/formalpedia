-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ArithNMLift_hyps_inhabited_fd347ee7162c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:47:06.01057+00:00
-- url     : https://prove2.me/submissions/6e70164c-0fc4-48f0-998d-7f765df61522

import Mathlib
import Definitions.hex_05.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMSmallSection
import Definitions.hex_1d.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMLift
import Definitions.hex_bc.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StAmpleOnModelRestrict
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_73.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ArithNMInhabitants
import Theorems.hex_b0.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isSemipositiveRel_a532f63c3660
import Theorems.hex_f5.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isAmpleOnModel_7e49cc61c807
import Theorems.hex_2c.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isBoundedH_one_3fb02014d979
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_78.hex_58.Thm_P2M_GroundTheory_Heights__Heights_unitPoint_isArithVar_bee5c872afd6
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
namespace ArithNMLift
theorem _root_.solution :
    Geo.IsArithVar (Geo.mCoordIdeal (ι := blockIdx fun _ : Unit ↦ 0) unitPoint) (0 + 1) ∧
      (⊥ : Ideal (Geo.MRing (blockIdx fun _ : Unit ↦ 0))) ≤ Geo.mCoordIdeal unitPoint ∧
      Geo.IsSemipositiveRel ⊥ (Geo.mCoordIdeal (ι := blockIdx fun _ : Unit ↦ 0) unitPoint) NMPointZero.line ∧
      Geo.IsConjInvariantH NMPointZero.line ∧
      IsAmpleOnModel (ι := blockIdx fun _ : Unit ↦ 0) unitPoint NMPointZero.line.a ∧
      (∃ m : ℕ, 1 ≤ m ∧ ∃ s ∈ Geo.chartLat (ι := blockIdx fun _ : Unit ↦ 0) unitPoint
          (GroundTheory.Heights₂.Heights.Inter.hermZpow NMPointZero.line m).a 1, s ≠ 0 ∧
        ∃ c : ℝ, c < 1 ∧ IsBoundedH (Geo.mCoordIdeal (ι := blockIdx fun _ : Unit ↦ 0) unitPoint) unitPoint
          (GroundTheory.Heights₂.Heights.Inter.hermZpow NMPointZero.line m) 1 c s) ∧
      (∀ (W : Ideal (Geo.MRing (blockIdx fun _ : Unit ↦ 0))) (e : ℕ), Geo.IsArithVar W (e + 1) →
        Geo.mCoordIdeal unitPoint ≤ W → e < 0 →
        ∀ (Ω' : Type) [Field Ω'] (y' : (Σ k, (blockIdx fun _ : Unit ↦ 0) k) → Ω'),
          Geo.mCoordIdeal y' = W → IsGenBySmallSections y' NMPointZero.line) := by
  refine ⟨unitPoint_isArithVar, bot_le, NMPointZero.isSemipositiveRel _ _, fun _ => rfl, NMPointZero.isAmpleOnModel,
    ⟨1, le_rfl, 1, fun c _ => ?_, one_ne_zero, 1 / 2, by norm_num, NMPointZero.isBoundedH_one⟩,
    fun _ e _ _ he => absurd he (Nat.not_lt_zero e)⟩
  simp [unitPoint]
end ArithNMLift
end GroundTheory.Heights₂.Heights.Targets
