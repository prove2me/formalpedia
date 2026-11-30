-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.AcycPf.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:46:00.847863+00:00
-- url     : https://prove2.me/submissions/6a7fc444-de83-452f-accc-eb9767d68baf

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
import Theorems.hex_78.hex_f8.Thm_LateralTheory_EtaleFoundations_AcycPf_cone_zero
import Theorems.hex_e4.hex_b1.Thm_LateralTheory_EtaleFoundations_AcycPf_cone_succ
import Theorems.hex_9d.hex_08.Thm_LateralTheory_EtaleFoundations_AcycPf_vertex_zero_apply
import Theorems.hex_9f.hex_fb.Thm_LateralTheory_EtaleFoundations_AcycPf_d_X
import Theorems.hex_36.hex_0d.Thm_LateralTheory_EtaleFoundations_AcycPf_H_X
import Theorems.hex_a4.hex_d2.Thm_LateralTheory_EtaleFoundations_AcycPf_Hg_zero
import Theorems.hex_f9.hex_68.Thm_LateralTheory_EtaleFoundations_AcycPf_Hg_succ
import Theorems.hex_f2.hex_ad.Thm_LateralTheory_EtaleFoundations_AcycPf_diffOne_zero
import Theorems.hex_37.hex_6d.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_second_face_of_vertex_eq_zero
import Theorems.hex_45.hex_d2.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_first_face_succ_alternating_sum
import Theorems.hex_3c.hex_ae.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_second_face_succ_alternating_sum
import Theorems.hex_52.hex_6e.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_first_face_cone_vertex_formula
import Theorems.hex_03.hex_95.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_first_face_cone_succ_formula
import Theorems.hex_d8.hex_14.Thm_LateralTheory_EtaleFoundations_AcycPf_simplex_pair_second_face_cone_succ_formula
import Theorems.hex_b9.hex_aa.Thm_LateralTheory_EtaleFoundations_AcycPf_alt_const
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
theorem _root_.solution {N : ℕ} (z : Pr N) (hz : z.1 + z.2.1 ≠ 0) :
    Pr.d N (H N (Finsupp.single z 1)) + H N (Pr.d N (Finsupp.single z 1)) = Finsupp.single z 1 := by
  obtain ⟨p, r, a, b⟩ := z
  change Pr.d N (H N (X p r a b)) + H N (Pr.d N (X p r a b)) = X p r a b
  cases p with
  | zero =>
    cases r with
    | zero => simp at hz
    | succ r =>
      rw [H_X, Hg_zero, map_add, d_X, d_X, d_X, simplex_pair_first_face_cone_vertex_formula, diffOne_zero, diffOne_zero, simplex_pair_second_face_cone_succ_formula, simplex_pair_second_face_succ_alternating_sum, simplex_pair_second_face_succ_alternating_sum]
      simp only [map_add, map_sub, map_sum, map_zsmul, H_X, Hg_zero, smul_add, Finset.sum_add_distrib, zero_add,
        pow_zero, pow_one, one_smul, neg_smul, map_zero]
      abel
  | succ p =>
    cases r with
    | zero =>
      rw [H_X, Hg_succ, d_X, d_X, simplex_pair_first_face_cone_succ_formula, simplex_pair_first_face_succ_alternating_sum, simplex_pair_second_face_of_vertex_eq_zero, simplex_pair_second_face_of_vertex_eq_zero]
      simp only [map_add, map_sub, map_sum, map_zsmul, H_X, smul_zero, add_zero, map_zero]
      simp only [Hg, smul_add, Finset.sum_add_distrib, alt_const, add_zero]
      abel
    | succ r =>
      rw [H_X, Hg_succ, d_X, d_X, simplex_pair_first_face_cone_succ_formula, simplex_pair_first_face_succ_alternating_sum, simplex_pair_second_face_succ_alternating_sum, simplex_pair_second_face_succ_alternating_sum]
      simp only [map_add, map_sub, map_sum, map_zsmul, H_X, Hg_succ, map_zero]
      simp only [Hg, smul_add, Finset.sum_add_distrib, alt_const, add_zero]
      have e : (-1 : ℤ) ^ (p + 2) = -(-1) ^ (p + 1) := by ring
      rw [e, neg_smul]
      abel
end LateralTheory.EtaleFoundations.AcycPf
