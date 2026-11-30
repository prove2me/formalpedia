-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.h2_bijective_of_surj_of_inj_on_cocycles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:23:29.415036+00:00
-- url     : https://prove2.me/submissions/808851f2-8133-4934-a912-8ef25243f760

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
import Theorems.hex_d3.hex_f8.Thm_GlobalTheory_CxTowerTwo_h2_mk
import Theorems.hex_16.hex_39.Thm_GlobalTheory_CxTowerTwo_h2_mk_eq_zero_iff_exists_d1
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C₁ : Type u} [Category.{0} C₁] {C₂ : Type u'} [Category.{0} C₂]
variable {K : Cx C₁} {K' : Cx C₂} (m : CxMap K K')
namespace GlobalTheory.CxTowerTwo
theorem _root_.solution (hs : ∀ y ∈ K'.Z2, ∃ x ∈ K.Z2, ∃ w, y = m.p2 x + K'.D1 w)
    (hi : ∀ x ∈ K.Z2, ∀ w, m.p2 x = K'.D1 w → ∃ v, K.D1 v = x) : Function.Bijective m.h2 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [h2_mk, h2_mk_eq_zero_iff_exists_d1] at hq
    obtain ⟨w, hw⟩ := hq
    exact (h2_mk_eq_zero_iff_exists_d1 _).2 (hi x hx w hw.symm)
  · intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, hx, w, hxw⟩ := hs y hy
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, ?_⟩
    rw [h2_mk, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
    refine ⟨w, ?_⟩
    show K'.D1 w = -m.p2 x + y
    rw [hxw]; abel
end GlobalTheory.CxTowerTwo
