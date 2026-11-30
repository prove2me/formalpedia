-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.Euler.card_OK_quot_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:16.554974+00:00
-- url     : https://prove2.me/submissions/108a5746-c7b3-48b5-bcb9-95c485fed586

import Definitions.hex_16.hex_14.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EulerDefs
import Definitions.hex_a2.hex_1d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EulerLatticeA
import Theorems.hex_d0.hex_4a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isIntegralClosure_OK
import Theorems.hex_0e.hex_12.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isScalarTower_zp_OK
import Theorems.hex_44.hex_fc.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isTorsionFree_zp_K
import Theorems.hex_5a.hex_29.Thm_ReciprocityTheory_Neutral_Cmp_card_quot_natCast_padicInt
import Theorems.hex_8d.hex_6a.Thm_ReciprocityTheory_Neutral_Cmp_card_quot_span_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.Euler
open _root_.Neutral.B1 Function
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
attribute [local instance] zpAlgOK
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.Euler
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : n ≠ 0) :
    Nat.card (OK p K ⧸ Ideal.span {(n : OK p K)}) = (p ^ padicValNat p n) ^ Module.finrank ℚ_[p] K := by
  have := isScalarTower_zp_OK p K
  have := isIntegralClosure_OK p K
  have := isTorsionFree_zp_K p K
  have : Module.Free ℤ_[p] (OK p K) := IsIntegralClosure.module_free ℤ_[p] ℚ_[p] K _
  have : Module.Finite ℤ_[p] (OK p K) := IsIntegralClosure.finite ℤ_[p] ℚ_[p] K _
  have hr := IsIntegralClosure.rank ℤ_[p] ℚ_[p] K (OK p K)
  have hn' : (n : OK p K) = algebraMap ℤ_[p] (OK p K) (n : ℕ) := (map_natCast _ _).symm
  rw [hn', ReciprocityTheory.Neutral.Cmp.card_quot_span_algebraMap (Module.finBasis ℤ_[p] (OK p K)),
    ReciprocityTheory.Neutral.Cmp.card_quot_natCast_padicInt p hn, Fintype.card_fin, hr]
end ReciprocityTheory.DiscreteGroups.LocalClassField.Euler
