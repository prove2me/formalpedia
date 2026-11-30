-- Prove2me | solution 1 for SphereOddDegree.classifyingHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:02:32.09875+00:00
-- url     : https://prove2.me/submissions/fc3063fc-35f2-480f-8748-8cb9fd0c21a9

import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Mathlib.Analysis.Normed.Module.Connected
import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Theorems.hex_38.hex_fb.Thm_SphereOddDegree_exists_classifyingHom_ne_one
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_71.hex_47.Thm_SphereOddDegree_GradedCupPullback_pow_succ
import Theorems.hex_27.hex_e0.Thm_SphereOddDegree_GradedCupPullback_pow_zero
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_82.hex_ae.Thm_SphereOddDegree_cochainCast_cast
import Theorems.hex_f5.hex_60.Thm_SphereOddDegree_cochainCast_zero
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_d0.hex_96.Thm_SphereOddDegree_cupPowZMod2_succ
import Theorems.hex_4c.hex_9e.Thm_SphereOddDegree_cupPowZMod2_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_e0.hex_3b.Thm_SphereOddDegree_inducedOnRPFiberEquiv_apply
import Theorems.hex_90.hex_41.Thm_SphereOddDegree_inducedOnRPFiberMap_coe
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_8e.hex_23.Thm_SphereOddDegree_projLiftPath_zero
import Theorems.hex_00.hex_b2.Thm_SphereOddDegree_projMonodromyEquiv_apply
import Theorems.hex_c3.hex_48.Thm_SphereOddDegree_projMonodromyHom_apply
import Theorems.hex_bd.hex_f6.Thm_SphereOddDegree_projMonodromy_symm_apply_left
import Theorems.hex_ff.hex_39.Thm_SphereOddDegree_projMonodromy_symm_apply_right
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_succ
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_zero
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.cochainCast_cast
attribute [local simp] SphereOddDegree.cochainCast_zero
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.cupPowZMod2_succ
attribute [local simp] SphereOddDegree.cupPowZMod2_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.inducedOnRPFiberEquiv_apply
attribute [local simp] SphereOddDegree.inducedOnRPFiberMap_coe
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.projLiftPath_zero
attribute [local simp] SphereOddDegree.projMonodromyEquiv_apply
attribute [local simp] SphereOddDegree.projMonodromyHom_apply
attribute [local simp] SphereOddDegree.projMonodromy_symm_apply_left
attribute [local simp] SphereOddDegree.projMonodromy_symm_apply_right
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id



set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (x : RP n) :
    Function.Surjective (classifyingHom n x) := by
  intro g
  by_cases hg : g = 1
  · exact ⟨1, hg.symm ▸ map_one _⟩
  · obtain ⟨a, ha⟩ := exists_classifyingHom_ne_one n hn x
    have h_two (u v : Multiplicative (ZMod 2)) (hu : u ≠ 1) (hv : v ≠ 1) : u = v := by
      have hu_add : Multiplicative.toAdd u ≠ 0 := by
        intro h; apply hu; exact Multiplicative.toAdd.injective (by simpa using h)
      have hv_add : Multiplicative.toAdd v ≠ 0 := by
        intro h; apply hv; exact Multiplicative.toAdd.injective (by simpa using h)
      have hu1 : Multiplicative.toAdd u = 1 := by
        generalize hu_var : Multiplicative.toAdd u = u_val
        rw [hu_var] at hu_add
        fin_cases u_val <;> [contradiction; rfl]
      have hv1 : Multiplicative.toAdd v = 1 := by
        generalize hv_var : Multiplicative.toAdd v = v_val
        rw [hv_var] at hv_add
        fin_cases v_val <;> [contradiction; rfl]
      apply Multiplicative.toAdd.injective
      rw [hu1, hv1]
    exact ⟨a, h_two (classifyingHom n x a) g ha hg ▸ rfl⟩
end SphereOddDegree
