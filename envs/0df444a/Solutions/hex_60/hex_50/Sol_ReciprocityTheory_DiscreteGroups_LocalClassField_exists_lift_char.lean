-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_lift_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:23:38.781455+00:00
-- url     : https://prove2.me/submissions/51d764e7-42a6-4cff-8506-cb7175a3e612

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (χ : charGrp (GK p K)) : ∃ t : GK p K → ℚ, IsLocallyConstant t ∧
    ∀ g, (QuotientAddGroup.mk (t g) : QZ) = χ.1 (Additive.ofMul g) :=
  ⟨fun g => (χ.1 (Additive.ofMul g)).out,
    (show IsLocallyConstant fun g : GK p K => χ.1 (Additive.ofMul g) from χ.2).comp Quotient.out,
    fun _ => QuotientAddGroup.out_eq' _⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
