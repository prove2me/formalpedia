-- Prove2me | solution 1 for LateralTheory.E.PointwisePf.pushColim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:16:12.138822+00:00
-- url     : https://prove2.me/submissions/fdde58af-a5e5-4df3-924f-8fbb265a503f

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_3b.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_PointwisePf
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.PointwisePf
namespace LateralTheory.E.PointwisePf
theorem _root_.solution : PushColim := by
  intro D Y' O φ' o J _ _ F t s hs ho
  have : ReflectsColimitsOfShape J (Under.forget D) := reflectsColimitsOfShape_of_reflectsIsomorphisms
  have : (Under.pushout φ').IsLeftAdjoint := ⟨_, ⟨Under.mapPushoutAdj φ'⟩⟩
  have h1 : IsColimit ((Under.forget D).mapCocone (cone o F t s ho)) :=
    IsColimit.ofIsoColimit hs (Cocone.ext (Iso.refl _) (by intro j; exact Category.comp_id _))
  have hK : IsColimit (cone o F t s ho) := isColimitOfReflects (Under.forget D) h1
  have hP := isColimitOfPreserves (Under.pushout φ') hK
  have hc := isColimitOfPreserves (Under.forget Y') hP
  refine ⟨_, _, hc, fun j => pushout.inr (t.app j) φ', fun j => pushout.inl (t.app j) φ', pushout.inr o φ', pushout.inl o φ',
    fun j => (IsPushout.of_hasPushout (t.app j) φ').flip, ?_, ?_, ?_, ?_, (IsPushout.of_hasPushout o φ').flip⟩
  · intro j k f; simp [Under.pushout]; exact pushout.inr_desc _ _ _
  · intro j k f; simp [Under.pushout]; exact pushout.inl_desc _ _ _
  · intro j; simp [Under.pushout]; exact pushout.inr_desc _ _ _
  · intro j; simp [Under.pushout]; exact pushout.inl_desc _ _ _
end LateralTheory.E.PointwisePf
