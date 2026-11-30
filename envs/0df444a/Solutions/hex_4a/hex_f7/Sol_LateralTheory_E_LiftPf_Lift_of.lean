-- Prove2me | solution 1 for LateralTheory.E.LiftPf.Lift_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:50.735671+00:00
-- url     : https://prove2.me/submissions/6760ec9b-77dc-4365-8783-17ecb1cc4d43

import Definitions.hex_5b.hex_25.Def_Development_EtaleCohomology_EtaleSheaves_PartCPf
import Definitions.hex_ae.hex_eb.Def_Development_EtaleCohomology_EtaleSheaves_LiftPf
import Theorems.hex_1e.hex_8a.Thm_LateralTheory_E_LiftPf_refine_exists
import Theorems.hex_8b.hex_65.Thm_LateralTheory_E_LiftPf_natHom
import Theorems.hex_6e.hex_f0.Thm_LateralTheory_E_LiftPf_isUnit_comp
import Theorems.hex_26.hex_9a.Thm_LateralTheory_E_LiftPf_mem_of_comp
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



set_option autoImplicit false
noncomputable section
open Polynomial LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.LiftPf
variable {B : Type} [CommRing B]
namespace LateralTheory.E.LiftPf
theorem _root_.solution : LateralTheory.E.PartCPf.Lift := by
  classical
  intro B _ I P p a₀ n r f hp hfi hfo hfs hy
  obtain ⟨Q, h, hL⟩ := refine_exists P (fun l => Ideal.Quotient.mk I (f l)) hfi hfo hfs
  choose L hLg using fun g : Q.1 => hL g.1 g.2
  refine ⟨Q, h, fun g => stageMap I h (r (L g)) g, ?_, ?_⟩
  · rw [hp, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, IsRoot.def, eval_prod, eval_sub, eval_X, eval_C]
    funext g
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ (L g)) (by simp)
  · apply mem_of_comp
    intro g
    have hw : βP I Q (f (L g)) * stageMap I h (a₀ - r (L g)) ∈ I.map (βP I Q) := by
      have := Ideal.mem_map_of_mem (stageMap I h) (hy (L g))
      rw [Ideal.map_map, natHom, map_mul, ← RingHom.comp_apply, natHom] at this
      exact this
    have hmem : f (L g) ∈ S I g.1 := ⟨1, by rw [mul_one, mul_comm]; exact hLg g⟩
    obtain ⟨u, hu⟩ := isUnit_comp I Q g (f (L g)) hmem
    refine ⟨_, hw, -(↑u⁻¹ : Localization (S I g.1)), ?_⟩
    simp only [Pi.sub_apply, Pi.mul_apply, map_sub]
    rw [← hu]
    linear_combination (stageMap I h a₀ g - stageMap I h (r (L g)) g) * u.inv_mul
end LateralTheory.E.LiftPf
