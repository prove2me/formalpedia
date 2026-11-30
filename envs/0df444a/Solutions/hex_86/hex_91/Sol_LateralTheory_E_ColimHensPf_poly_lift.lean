-- Prove2me | solution 1 for LateralTheory.E.ColimHensPf.poly_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:13.663799+00:00
-- url     : https://prove2.me/submissions/84f40737-706d-4e83-897f-3a7f390c2a9d

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
import Theorems.hex_12.hex_70.Thm_LateralTheory_E_ColimHensPf_iota_nat
import Theorems.hex_1f.hex_1c.Thm_LateralTheory_E_ColimHensPf_rep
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
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.ColimHensPf
variable {B : Type} [CommRing B] {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}}
  (β : (Functor.const J).obj (CommRingCat.of B) ⟶ D) {c : Cocone D}
variable (hc : IsColimit c)
include hc
namespace LateralTheory.E.ColimHensPf
theorem _root_.solution (g : Polynomial c.pt) : ∃ j, g ∈ Polynomial.lifts (c.ι.app j).hom := by
  have mono : ∀ {j j' : J} (f : j ⟶ j') (g : Polynomial c.pt),
      g ∈ Polynomial.lifts (c.ι.app j).hom → g ∈ Polynomial.lifts (c.ι.app j').hom := by
    intro j j' f g ⟨q, hq⟩
    refine ⟨q.map (D.map f).hom, ?_⟩
    have h : (c.ι.app j').hom.comp (D.map f).hom = (c.ι.app j).hom := RingHom.ext (iota_nat c f)
    simp only [Polynomial.coe_mapRingHom] at hq ⊢
    rw [Polynomial.map_map, h, hq]
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨j1, h1⟩ := hp
    obtain ⟨j2, h2⟩ := hq
    exact ⟨_, add_mem (mono (IsFiltered.leftToMax j1 j2) _ h1)
      (mono (IsFiltered.rightToMax j1 j2) _ h2)⟩
  | monomial n a =>
    obtain ⟨j, y, hy⟩ := rep hc a
    exact ⟨j, Polynomial.monomial_mem_lifts n ⟨y, hy⟩⟩
end LateralTheory.E.ColimHensPf
