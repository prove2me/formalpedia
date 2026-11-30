-- Prove2me | solution 1 for LateralTheory.E.ColimHensPf.memK_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:12:13.528181+00:00
-- url     : https://prove2.me/submissions/5e9d3abb-b7eb-482f-b8f5-cdca6aa9f188

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
import Theorems.hex_12.hex_70.Thm_LateralTheory_E_ColimHensPf_iota_nat
import Theorems.hex_c9.hex_9a.Thm_LateralTheory_E_ColimHensPf_mapI
import Theorems.hex_fd.hex_5f.Thm_LateralTheory_E_ColimHensPf_zero_later
import Theorems.hex_be.hex_3f.Thm_LateralTheory_E_ColimHensPf_Krep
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
theorem _root_.solution (I : Ideal B) {j : J} (y : D.obj j) (hy : (c.ι.app j).hom y ∈ I.map (phi β c)) :
    ∃ (j' : J) (f : j ⟶ j'), (D.map f).hom y ∈ I.map (β.app j').hom := by
  obtain ⟨j1, x, hx, hxe⟩ := Krep β hc I hy
  let l := IsFiltered.leftToMax j j1
  let r := IsFiltered.rightToMax j j1
  obtain ⟨j', g, hg⟩ := zero_later hc ((D.map l).hom y - (D.map r).hom x)
    (by rw [map_sub, iota_nat, iota_nat, hxe, sub_self])
  refine ⟨j', l ≫ g, ?_⟩
  rw [map_sub, sub_eq_zero] at hg
  have : (D.map (l ≫ g)).hom y = (D.map (r ≫ g)).hom x := by simpa using hg
  rw [this]
  exact mapI β I _ hx
end LateralTheory.E.ColimHensPf
