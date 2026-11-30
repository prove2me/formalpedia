-- Prove2me | solution 1 for LateralTheory.E.LeafRoofEtPf.LeafRoofEt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:33:56.288131+00:00
-- url     : https://prove2.me/submissions/eea1c010-55c0-4f91-8cec-0208c2e8e944

import Definitions.hex_dd.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofPf
import Definitions.hex_cf.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPf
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
open LateralTheory.E.t_E6Cut
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofEtPf
namespace LateralTheory.E.LeafRoofEtPf
theorem _root_.solution (h : LeafRoofEtP) : LateralTheory.E.LeafRoofPf.LeafRoofEt := by
  intro d C B _ _ φ hφ
  obtain ⟨P, _, a, b, m, e, ha, hb, hab, hma, hmb, hme, he, hk⟩ := h d φ hφ
  refine ⟨P, inferInstance, a, b, m, 1 - e, ha, hb, hab, hma, hmb, by simp [hme], fun x hx => ⟨1, ?_⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hk x hx)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have : (1 - e) ^ 1 * (y + r * e) = (1 - e) * y - r * (e * e - e) := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ he)
end LateralTheory.E.LeafRoofEtPf
