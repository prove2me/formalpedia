-- Prove2me | solution 1 for LateralTheory.E.LeafRoofPf.qiso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:12.954659+00:00
-- url     : https://prove2.me/submissions/d00d31bf-2e7a-4f26-a55b-d9befba18e89

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_dd.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofPf
namespace LateralTheory.E.LeafRoofPf
theorem _root_.solution {B W D : Type} [CommRing B] [CommRing W] [CommRing D] (α : B →+* W) (I : Ideal B) (h : W →+* D)
    (hI : ∀ x, h (α x) = 0 ↔ x ∈ I) (hs : ∀ w, ∃ x, h w = h (α x)) (hk : ∀ w, h w = 0 → w ∈ I.map α) :
    QIso α I := by
  have hle : I.map α ≤ RingHom.ker h := Ideal.map_le_iff_le_comap.mpr fun x hx => by
    simpa [RingHom.mem_ker] using (hI x).mpr hx
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [Ideal.quotientMap_mk] at hxy
    rw [Ideal.Quotient.eq] at hxy ⊢
    apply (hI _).mp
    have := hle (by simpa [map_sub] using hxy)
    simpa [RingHom.mem_ker, map_sub] using this
  · intro w
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨x, hx⟩ := hs w
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    simp only [Ideal.quotientMap_mk]
    rw [Ideal.Quotient.eq]
    exact hk _ (by simp [map_sub, hx])
end LateralTheory.E.LeafRoofPf
