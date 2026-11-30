-- Prove2me | solution 1 for LateralTheory.E.PullMonoPf.colimMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:52:29.503084+00:00
-- url     : https://prove2.me/submissions/a877e6cd-9296-4e96-a60a-0e7bada0fe69

import Definitions.hex_d6.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf
import Definitions.hex_f7.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_PullMonoPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.PullMonoPf
universe u
variable {X : Scheme.{0}} (V : Scheme.{0})
namespace LateralTheory.E.PullMonoPf
theorem _root_.solution {S : Type 1} [Ring S] {F F' : KK (X := X) V ⥤ ModuleCat.{1} S} [HasColimit F] [HasColimit F']
    (φ : F ⟶ F') [Mono φ] : Mono (colimMap φ) := by
  have h : colimit.pre F (Iota V) ≫ colimMap φ = colimMap (Functor.whiskerLeft (Iota V) φ) ≫ colimit.pre F' (Iota V) := by
    apply colimit.hom_ext; intro j; simp
  have hm : Mono (colimMap (Functor.whiskerLeft (Iota V) φ)) := by
    have : Mono (Functor.whiskerLeft (Iota V) φ) := by
      rw [NatTrans.mono_iff_mono_app]; intro k; dsimp; infer_instance
    haveI : PreservesFiniteLimits (colim : (Discrete (ULift.{1} (V ⟶ X)) ⥤ ModuleCat.{1} S) ⥤ _) := inferInstance
    haveI : (colim : (Discrete (ULift.{1} (V ⟶ X)) ⥤ ModuleCat.{1} S) ⥤ _).PreservesMonomorphisms :=
      inferInstance
    exact (colim : (Discrete (ULift.{1} (V ⟶ X)) ⥤ ModuleCat.{1} S) ⥤ _).map_mono (Functor.whiskerLeft (Iota V) φ)
  have : colimMap φ = inv (colimit.pre F (Iota V)) ≫ colimMap (Functor.whiskerLeft (Iota V) φ) ≫ colimit.pre F' (Iota V) := by
    rw [← h, IsIso.inv_hom_id_assoc]
  rw [this]; infer_instance
end LateralTheory.E.PullMonoPf
