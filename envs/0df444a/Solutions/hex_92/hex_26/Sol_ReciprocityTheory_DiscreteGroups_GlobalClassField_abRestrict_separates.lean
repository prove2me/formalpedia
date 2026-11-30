-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.GlobalClassField.abRestrict_separates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:06:43.347141+00:00
-- url     : https://prove2.me/submissions/ee5d769b-6e13-4488-aae0-28c7c654bcda

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_7f.hex_26.Def_ReciprocityTheory_ClassFieldTheory_GlobalClassField_AsGabLim
import Theorems.hex_be.hex_cf.Thm_ReciprocityTheory_DiscreteGroups_GlobalClassField_toAb_surjective
import Theorems.hex_df.hex_ec.Thm_ReciprocityTheory_DiscreteGroups_GlobalClassField_abRestrict_toAb_eq_one_iff
import Theorems.hex_10.hex_de.Thm_ReciprocityTheory_DiscreteGroups_GlobalClassField_mem_closure_commutator_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.GlobalClassField
open _root_.Neutral.B1 Topology Function
open scoped commutatorElement
variable {F : Type*} [Field F] {L L' : IntermediateField F (AlgebraicClosure F)}
namespace ReciprocityTheory.DiscreteGroups.GlobalClassField
theorem _root_.solution [CharZero F] (x : Field.absoluteGaloisGroupAbelianization F)
    (hx : ∀ (L : IntermediateField F (AlgebraicClosure F)) (h : IsFiniteAbelian F L), abRestrict F L h x = 1) : x = 1 := by
  obtain ⟨g, rfl⟩ := toAb_surjective x
  refine (QuotientGroup.eq_one_iff g).2 ((mem_closure_commutator_iff g).2 fun L hL => ?_)
  exact (abRestrict_toAb_eq_one_iff hL g).1 (hx L hL)
end ReciprocityTheory.DiscreteGroups.GlobalClassField
