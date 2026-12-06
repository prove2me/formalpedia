-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:47:04.117099+00:00
-- url     : https://prove2.me/submissions/04065e90-c5e6-4b5f-8e74-8584c3522d4e

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Theorems.hex_c4.hex_c5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_mul
import Theorems.hex_52.hex_51.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_one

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
theorem _root_.solution (a : Kˣ) (n : ℕ) (χ : charGrp (GK p K)) : pairK p K (a ^ n) χ = n • pairK p K a χ := by
  induction n with
  | zero => rw [pow_zero, pairK_one, zero_smul]
  | succ n ih => rw [pow_succ, pairK_mul, ih, succ_nsmul]
end ReciprocityTheory.DiscreteGroups.LocalClassField
