-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.card_BrKer_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:40:08.711488+00:00
-- url     : https://prove2.me/submissions/82a21528-9efb-4903-b2dd-bf049c5ea6ef

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound
import Theorems.hex_34.hex_8f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_BrKer_cyclic
import Theorems.hex_7c.hex_7b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_GalLK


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L)
    [(subG p K L).Normal] (hp : (degLK p K L).Prime) : Nat.card (BrKer h) = degLK p K L := by
  have : Fact (degLK p K L).Prime := ⟨hp⟩
  have hc : IsCyclic (GalLK p K L) := isCyclic_of_prime_card (p := degLK p K L) card_GalLK
  obtain ⟨g₀, hg⟩ := hc.exists_generator
  exact card_BrKer_cyclic hK hL h g₀ hg
end ReciprocityTheory.DiscreteGroups.LocalClassField
