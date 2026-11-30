-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.AcycPf.simplex_pair_first_face_cone_vertex_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:36:00.583761+00:00
-- url     : https://prove2.me/submissions/0a9ed38e-c3eb-480b-8e0d-6d7b4076c5dc

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
import Theorems.hex_78.hex_f8.Thm_LateralTheory_EtaleFoundations_AcycPf_cone_zero
import Theorems.hex_e4.hex_b1.Thm_LateralTheory_EtaleFoundations_AcycPf_cone_succ
import Theorems.hex_9d.hex_08.Thm_LateralTheory_EtaleFoundations_AcycPf_vertex_zero_apply
import Theorems.hex_39.hex_77.Thm_P2M_LateralTheory_EtaleFoundations_AcycPf__0_cone_7dadf20e28f9
import Theorems.hex_bd.hex_3b.Thm_P2M_LateralTheory_EtaleFoundations_AcycPf__1_cone_56bc7b4771e4
import Theorems.hex_45.hex_d2.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_first_face_succ_alternating_sum
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


attribute [local simp] LateralTheory.EtaleFoundations.AcycPf.cone_zero
attribute [local simp] LateralTheory.EtaleFoundations.AcycPf.cone_succ
attribute [local simp] LateralTheory.EtaleFoundations.AcycPf.vertex_zero_apply

set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf
namespace LateralTheory.EtaleFoundations.AcycPf
theorem _root_.solution {N r : ℕ} (a : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨1, r, cone a, b⟩ : Pr N) = X 0 r a b - X 0 r v0 b := by
  rw [simplex_pair_first_face_succ_alternating_sum, Fin.sum_univ_two]
  have h1 : SimplexCategory.δ (1 : Fin 2) ≫ cone a = v0 := δ1_cone a
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, δ0_cone, h1, neg_smul, sub_eq_add_neg]
end LateralTheory.EtaleFoundations.AcycPf
