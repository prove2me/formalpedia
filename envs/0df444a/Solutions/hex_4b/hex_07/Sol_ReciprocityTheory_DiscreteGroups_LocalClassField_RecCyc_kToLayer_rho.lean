-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.kToLayer_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:35:35.554167+00:00
-- url     : https://prove2.me/submissions/45b6bc53-e772-41e2-832b-6d77fa7c5ce8

import Mathlib
import Definitions.hex_3d.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicA
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
import Theorems.hex_1d.hex_bf.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layer_invariant_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
theorem _root_.solution [(subG p K L).Normal] (g : GalLK p K L) (a : Additive Kˣ) :
    (layer p K L).rho g (kToLayer p K L a) = kToLayer p K L a :=
  (layer_invariant_iff _).2 (ofK_mem p K a) g
end ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
