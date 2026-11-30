-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicGeo.lift_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:23:35.478209+00:00
-- url     : https://prove2.me/submissions/6994e6dd-e4b8-486c-9850-96cb5b69fe09

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicGeo
namespace CrystallineSemistableComparison.AdicGeo
theorem _root_.solution {X S Z Y : Scheme.{0}} (u : Y ⟶ X) (f : X ⟶ S) (g : Z ⟶ S) (fY : Y ⟶ S) (hf : u ≫ f = fY) :
    (IsOpenImmersion u → IsOpenImmersion (pullback.lift (pullback.fst fY g ≫ u) (pullback.snd fY g)
      (by rw [Category.assoc, hf, pullback.condition]) : pullback fY g ⟶ pullback f g)) ∧
    Set.range (pullback.lift (pullback.fst fY g ≫ u) (pullback.snd fY g)
      (by rw [Category.assoc, hf, pullback.condition]) : pullback fY g ⟶ pullback f g) =
      pullback.fst f g ⁻¹' Set.range u := by
  subst hf
  have key : (pullback.lift (pullback.fst (u ≫ f) g ≫ u) (pullback.snd (u ≫ f) g)
      (by rw [Category.assoc, pullback.condition]) : pullback (u ≫ f) g ⟶ pullback f g) =
      pullback.map (u ≫ f) g f g u (𝟙 Z) (𝟙 S) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp
  refine ⟨fun hu => ?_, ?_⟩
  · have hsq : IsPullback (pullback.lift (pullback.fst (u ≫ f) g ≫ u) (pullback.snd (u ≫ f) g)
        (by rw [Category.assoc, pullback.condition]) : pullback (u ≫ f) g ⟶ pullback f g)
        (pullback.fst (u ≫ f) g) (pullback.fst f g) u := by
      refine IsPullback.of_right (h₁₂ := pullback.snd f g) (h₂₂ := f) (v₁₃ := g) ?_ (by simp)
        (IsPullback.of_hasPullback f g).flip
      rw [pullback.lift_snd]
      exact (IsPullback.of_hasPullback (u ≫ f) g).flip
    exact MorphismProperty.of_isPullback hsq.flip hu
  · rw [key, Scheme.Pullback.range_map]
    simp
end CrystallineSemistableComparison.AdicGeo
