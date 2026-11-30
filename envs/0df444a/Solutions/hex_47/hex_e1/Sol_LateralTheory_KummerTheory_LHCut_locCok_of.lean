-- Prove2me | solution 1 for LateralTheory.KummerTheory.LHCut.locCok_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:23.54101+00:00
-- url     : https://prove2.me/submissions/7c6103da-c77a-49a3-a2d6-bbe33a3085b0

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_72.hex_8d.Def_Development_EtaleCohomology_KummerTheory_LocCokPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
namespace LateralTheory.KummerTheory.LHCut
theorem _root_.solution (hA : AffNbhd) (hC : CokAff) : LocCok := by
  intro h2 h6 hb1 q _ X R p _ _ hq i r c M N n hiso U u x
  obtain ⟨B, s, ι, _, b, hs, hb'⟩ := hA U u
  let g0 : Over.mk (Spec.map s) ⟶ U := Over.homMk ι hs
  obtain ⟨C, t, ht, ⟨w, hw⟩, y, hy⟩ := hC h2 h6 hb1 q p hq i r c M N n hiso B s b
    (pull _ (sch.map (rst p g0)) _ _ x)
  have : Etale (Spec.map t) := (HasRingHomProperty.Spec_iff (P := @Etale)).2 ht
  let g : Over.mk (Spec.map (s ≫ t)) ⟶ U := Over.homMk (Spec.map t ≫ ι) (by simp [hs, Spec.map_comp])
  refine ⟨Over.mk (Spec.map (s ≫ t)), g, ⟨?_, w, ?_⟩, y, ?_⟩
  · show Etale (Spec.map t ≫ ι); infer_instance
  · show (Spec.map t ≫ ι) w = u
    rw [Scheme.Hom.comp_apply, hw, hb']
  · show lh q p (Spec.map (s ≫ t)) i r c M n y = _
    have key : bcMap p s (s ≫ t) t rfl ≫ rst p g0 = rst p g := by
      apply pullback.hom_ext
      · simp only [bcMap, rst, g, g0, pullback.map, Over.homMk_left, Category.assoc, Category.comp_id]
        erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
        rfl
      · simp only [bcMap, rst, g, g0, pullback.map, Over.homMk_left, Category.assoc, Category.comp_id]
        erw [pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]
        simp only [Category.assoc]
        rfl
    rw [hy, ← pull_comp, ← Functor.map_comp, key]
end LateralTheory.KummerTheory.LHCut
