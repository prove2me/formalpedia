-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.MonoEpiPf.sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:01.374945+00:00
-- url     : https://prove2.me/submissions/9b555447-5b20-4cb8-ac10-96bc2afc3d83

import Definitions.hex_c4.hex_5d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiSectionCriteria
import Definitions.hex_38.hex_7e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiIffSectionsOfSeparation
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MonoEpiPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.MonoEpiPf
theorem _root_.solution {F : Shv R} {U : Scheme.{0}} (a : Sec F U)
    (h : Loc U fun _ g => Sec.res g a = 0) : a = 0 := by
  obtain ⟨S, hS, hP⟩ := h
  have key := Presheaf.IsSheaf.hom_ext F.property ⟨S, hS⟩
    (ModuleCat.ofHom (LinearMap.toSpanSingleton (ULift.{1} R) _ a)) 0 (by
      intro I
      ext
      have := hP _ I.f I.hf
      simp only [Sec.res] at this
      simp [LinearMap.toSpanSingleton_apply, this])
  have := congrArg (fun f => f.hom (1 : ULift.{1} R)) key
  simpa using this
end LateralTheory.EtaleFoundations.MonoEpiPf
