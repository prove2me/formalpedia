-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.eq_lubinTateFormalGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:00.190431+00:00
-- url     : https://prove2.me/submissions/412c4206-b88f-4ae2-afa4-d6cb98c56540

import Mathlib
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Theorems.hex_aa.hex_3a.Thm_GroundTheory_LocalField_FormalGroup_eq_lubinTateLift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (IsLocalRing.ResidueField A)] {π : A} {f g h : PowerSeries A}
variable (hπ : Irreducible π)
include hπ
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f) (F : FormalGroup A) (φ : Hom F F)
    (hφ : φ.toPowerSeries = f) : F = lubinTateFormalGroup hπ hf := by
  apply FormalGroup.ext
  refine eq_lubinTateLift hπ hf hf (![1, 1] : Fin 2 → A) ?_ ?_
  · have h2 := two_le_order_higher F
    have e : higher F = F.toPowerSeries - X 0 - X 1 := rfl
    rwa [e, sub_sub, ← one_mul (X 0 : MvPowerSeries (Fin 2) A), ← one_mul (X 1 : MvPowerSeries (Fin 2) A),
      ← map_one (C : A →+* MvPowerSeries (Fin 2) A), ← linearForm_fin_two] at h2
  · have := φ.map_add
    rw [hφ] at this
    rw [substEach_fin_two]
    exact this
end GroundTheory.LocalField.FormalGroup
