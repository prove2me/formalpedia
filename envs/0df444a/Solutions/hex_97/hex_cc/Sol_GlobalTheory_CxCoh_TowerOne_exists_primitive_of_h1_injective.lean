-- Prove2me | solution 1 for GlobalTheory.CxCoh.TowerOne.exists_primitive_of_h1_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:21:00.242731+00:00
-- url     : https://prove2.me/submissions/e7c71095-054a-46a9-9718-4a7a7fb81ebd

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_e9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1BijectiveOfExhaustingFiltration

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
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.TowerOne
universe u u'
variable {C : Type u} [Category.{0} C] {C' : Type u'} [Category.{0} C'] {K : Cx C} {K' : Cx C'}
namespace GlobalTheory.CxCoh.TowerOne
theorem _root_.solution (m : CxMap K K') (hm : Function.Injective m.h1) (z : K.T1) (hz : z ∈ K.Z1)
    (g : K'.M0.c0) (h : m.p1 z = K'.D0 g) : ∃ g', K.D0 g' = z := by
  have h0 : m.h1 (QuotientAddGroup.mk ⟨z, hz⟩ : K.H1) = 0 := by
    change (QuotientAddGroup.mk (m.z1 ⟨z, hz⟩) : K'.H1) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨g, h.symm⟩
  have h1 := hm (h0.trans (map_zero m.h1).symm)
  rw [QuotientAddGroup.eq_zero_iff] at h1
  exact h1
end GlobalTheory.CxCoh.TowerOne
