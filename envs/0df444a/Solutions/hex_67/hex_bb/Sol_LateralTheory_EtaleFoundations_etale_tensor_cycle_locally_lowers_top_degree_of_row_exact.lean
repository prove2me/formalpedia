-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tensor_cycle_locally_lowers_top_degree_of_row_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:53:07.860155+00:00
-- url     : https://prove2.me/submissions/202f97b8-826e-4525-a091-7d8ae72243db

import Definitions.hex_85.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCyclesLocallyLiftOfRowExactAndDescent
import Definitions.hex_a6.hex_49.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCycleLocallyLowersTopDegreeOfRowExact
import Theorems.hex_57.hex_3d.Thm_LateralTheory_EtaleFoundations_stD_lof
import Theorems.hex_1b.hex_ab.Thm_LateralTheory_EtaleFoundations_stD_lift
import Theorems.hex_07.hex_2d.Thm_LateralTheory_EtaleFoundations_stD_res
import Theorems.hex_3f.hex_e3.Thm_LateralTheory_EtaleFoundations_lift_res
import Theorems.hex_9e.hex_42.Thm_LateralTheory_EtaleFoundations_lof_reidx
import Theorems.hex_2b.hex_dd.Thm_LateralTheory_EtaleFoundations_stD_low
import Theorems.hex_7f.hex_9c.Thm_LateralTheory_EtaleFoundations_stD_top
import Theorems.hex_7a.hex_73.Thm_LateralTheory_EtaleFoundations_next_fix
import Theorems.hex_b6.hex_bf.Thm_LateralTheory_EtaleFoundations_prev_fix
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_71.hex_48.Thm_LateralTheory_EtaleFoundations_stair_loc_bind
import Theorems.hex_5f.hex_74.Thm_LateralTheory_EtaleFoundations_stair_loc_mono
import Theorems.hex_ec.hex_82.Thm_LateralTheory_EtaleFoundations_stair_res_res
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



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.EtaleFoundations

namespace LateralTheory.EtaleFoundations
theorem _root_.solution : EtaleTensorCycleLocallyLowersTopDegree := by
  intro R _ C J T τ hτ hrow w s U x hx hc
  have hc' : τ.lift U (w + 1) (stD C J U w (w + 1) rfl x) = 0 := by
    rw [stD_lift]; exact next_fix T w _ hc
  refine stair_loc_bind U _ _ (hτ.2 U (w + 1) _ hc') ?_
  intro V g hV
  have hy : ∀ p : ({p : ℤ × ℤ // p.1 + p.2 = w}), s < p.1.1 → Tens.res g w x p = 0 := by
    intro p hp; rw [Tens.res, DirectSum.lmap_apply, hx p hp, map_zero]
  have hrow0 : TensorProduct.map ((C.d s (s + 1)).hom.app (op V)).hom LinearMap.id
      (Tens.res g w x ⟨(s, w - s), by omega⟩) = 0 := by
    rw [← stD_top C J V w (w + 1) rfl s _ hy (by omega) (by omega), stD_res, hV]; rfl
  refine stair_loc_mono V _ _ (hrow s (w - s) V _ hrow0) ?_
  rintro W k ⟨e, he⟩
  have hlow : ∀ q : ({p : ℤ × ℤ // p.1 + p.2 = (w - 1)}), s - 1 < q.1.1 →
      (DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = (w - 1)})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = (w - 1)} => Sec (HomologicalComplex.X C q.1.1) W ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) W)) ⟨(s - 1, w - s), by omega⟩ e) q = 0 := by
    intro q hq
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
    intro he'; rw [he'] at hq; simp only at hq; omega
  refine ⟨Tens.res k w (Tens.res g w x) - stD C J W (w - 1) w (by omega)
      (DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = (w - 1)})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = (w - 1)} => Sec (HomologicalComplex.X C q.1.1) W ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) W)) ⟨(s - 1, w - s), by omega⟩ e), ?_, ?_⟩
  · intro p hp
    rw [DFinsupp.sub_apply]
    rcases lt_or_eq_of_le (show s ≤ p.1.1 by omega) with hps | hps
    · rw [stD_low C J W (w - 1) w (by omega) (s - 1) _ hlow p (by omega), sub_zero,
        show Tens.res k w (Tens.res g w x) p = TensorProduct.map ((C.X p.1.1).obj.map k.op).hom
          ((J.X p.1.2).obj.map k.op).hom (Tens.res g w x p) from DirectSum.lmap_apply _ _ _, hy p hps, map_zero]
    · obtain ⟨⟨a, b⟩, hab⟩ := p
      simp only at hps
      subst hps
      obtain rfl : b = w - s := by simp only at hab; omega
      rw [stD_lof, lof_reidx C J W w (s - 1) s (w - s) (by omega) _ (by omega), DFinsupp.add_apply, DFinsupp.smul_apply,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_eq_of_ne, smul_zero, add_zero,
        sub_eq_zero]
      · exact he.symm
      · intro he'; have := congrArg (fun q : ({p : ℤ × ℤ // p.1 + p.2 = w}) => q.1.1) he'; simp only at this; omega
  · obtain ⟨z', hz'⟩ := prev_fix T w (τ.lift W (w - 1)
      (DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = (w - 1)})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = (w - 1)} => Sec (HomologicalComplex.X C q.1.1) W ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) W)) ⟨(s - 1, w - s), by omega⟩ e))
    refine ⟨z', ?_⟩
    rw [map_sub, lift_res, lift_res, stair_res_res, stD_lift]
    exact congrArg (fun t => _ - t) hz'.symm
end LateralTheory.EtaleFoundations
