-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.GlobalClassField.abRestrict_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:30:56.952698+00:00
-- url     : https://prove2.me/submissions/3cef9f88-28a2-4e98-aa28-636a50d2d33d

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_7f.hex_26.Def_ReciprocityTheory_ClassFieldTheory_GlobalClassField_AsGabLim
import Theorems.hex_92.hex_26.Thm_ReciprocityTheory_DiscreteGroups_GlobalClassField_abRestrict_separates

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
theorem _root_.solution [CharZero F] {x y : Field.absoluteGaloisGroupAbelianization F}
    (hxy : ∀ (L : IntermediateField F (AlgebraicClosure F)) (h : IsFiniteAbelian F L),
      abRestrict F L h x = abRestrict F L h y) : x = y := by
  have := abRestrict_separates (x * y⁻¹) fun L h => by rw [map_mul, map_inv, hxy L h, mul_inv_cancel]
  exact mul_inv_eq_one.mp this
end ReciprocityTheory.DiscreteGroups.GlobalClassField
