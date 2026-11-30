-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.LeafAct_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:03:08.986945+00:00
-- url     : https://prove2.me/submissions/040ba822-a1c2-4c8e-8f77-9a8f26da947e

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_a5.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActPf
import Theorems.hex_fd.hex_b8.Thm_LateralTheory_CohomologicalPurity_Thom_ActPf_actSp_comp
import Theorems.hex_f3.hex_61.Thm_LateralTheory_CohomologicalPurity_Thom_ActPf_actSp_incl
import Theorems.hex_28.hex_2c.Thm_LateralTheory_CohomologicalPurity_Thom_ActPf_actSp_line
import Theorems.hex_2a.hex_da.Thm_LateralTheory_CohomologicalPurity_Thom_ActPf_actSp_pt
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_b4.hex_fc.Thm_LateralTheory_CohomologicalPurity_Thom_hom_ext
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open ActPf
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution : LeafAct := by
  intro d A _ M hM
  let gR : PR (d + 1) 0 A ⟶ PR (d + 1) 0 A :=
    prod.lift (actSp M hM (Nat.zero_le 1) prod.fst prod.snd) prod.snd
  let gL : PR (d + 1) 1 A ⟶ PR (d + 1) 1 A := prod.lift (actSp M hM le_rfl prod.fst prod.snd) prod.snd
  have hw : gL ≫ (pr d A).hom = (pr d A).hom ≫ gR := by
    apply prod.hom_ext
    · simp only [pr, Arrow.mk_hom, Category.assoc, prod.map_fst, prod.lift_fst, gL, gR]
      rw [prod.lift_fst_assoc, actSp_incl, actSp_comp, prod.map_fst, prod.map_snd, Category.comp_id]
    · simp only [pr, Arrow.mk_hom, Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, gL, gR]
  refine ⟨Arrow.homMk gL gR hw, ?_, ?_, ?_⟩
  · change gR ≫ prod.fst ≫ Pj.line (d + 1) 0 = _
    rw [prod.lift_fst_assoc, actSp_line]
  · change gR ≫ prod.snd = _
    exact prod.lift_snd _ _
  · intro x
    change chart x ≫ gR = _
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, actSp_comp, chart, prod.lift_fst, prod.lift_snd, actSp_pt, chart, prod.lift_fst]
    · rw [Category.assoc, prod.lift_snd, chart, chart, prod.lift_snd, prod.lift_snd]
end LateralTheory.CohomologicalPurity.Thom
