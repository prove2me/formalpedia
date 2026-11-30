-- Prove2me | solution 1 for LateralTheory.E.LeafPropsDescendPf.BaseChange.leafBaseChangePre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:43.915263+00:00
-- url     : https://prove2.me/submissions/90cac289-f627-4913-beea-bada22e10ef9

import Definitions.hex_42.hex_6b.Def_Development_EtaleCohomology_EtaleSheaves_PropertyDescent
import Definitions.hex_e0.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_PropertyDescent_BaseChange
import Theorems.hex_85.hex_73.Thm_LateralTheory_E_LeafPropsDescendPf_BaseChange_sq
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
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.BaseChange
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
namespace LateralTheory.E.LeafPropsDescendPf.BaseChange
theorem _root_.solution : LeafBaseChangePre := by
  intro k _ Ω _ _ R R' hR C0 C1 C2 c0 γ1 γ2 D0 D1 D2 q d1 d2 v0 v1 v2 hpre
  obtain ⟨-, -, -, p0, p1, p2, h1, h2⟩ := hpre
  let e1 : pullback (d1 ≫ q) (incl hR) ⟶ pullback q (incl hR) :=
    pullback.map _ _ _ _ d1 (𝟙 _) (𝟙 _) (by simp) (by simp)
  let e2 : pullback (d2 ≫ d1 ≫ q) (incl hR) ⟶ pullback (d1 ≫ q) (incl hR) :=
    pullback.map _ _ _ _ d2 (𝟙 _) (𝟙 _) (by simp) (by simp)
  have E1 : e1 ≫ pullback.snd q (incl hR) = pullback.snd (d1 ≫ q) (incl hR) := by
    simp only [e1, pullback.map, pullback.lift_snd, Category.comp_id]
  have E2 : e2 ≫ e1 ≫ pullback.snd q (incl hR) = pullback.snd (d2 ≫ d1 ≫ q) (incl hR) := by
    rw [E1]; simp only [e2, pullback.map, pullback.lift_snd, Category.comp_id]
  refine ⟨_, _, _, pullback.snd q (incl hR), e1, e2, pullback.lift v0 (c0 ≫ toR R') (cond hR p0),
    pullback.lift v1 ((γ1 ≫ c0) ≫ toR R') (cond hR p1), pullback.lift v2 ((γ2 ≫ γ1 ≫ c0) ≫ toR R') (cond hR p2),
    pullback.fst _ _, pullback.fst _ _, pullback.fst _ _, ⟨sq hR p0, ?_, ?_, ?_, ?_⟩,
    IsPullback.of_hasPullback _ _, ?_, ?_⟩
  · rw [E1]; exact sq hR p1
  · rw [E2]; exact sq hR p2
  · apply pullback.hom_ext
    · simp only [e1, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]; exact h1
    · simp only [e1, pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.comp_id]
  · apply pullback.hom_ext
    · simp only [e2, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]; exact h2
    · simp only [e2, pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.comp_id]
  · rw [E1]; exact IsPullback.of_hasPullback _ _
  · rw [E2]; exact IsPullback.of_hasPullback _ _
end LateralTheory.E.LeafPropsDescendPf.BaseChange
