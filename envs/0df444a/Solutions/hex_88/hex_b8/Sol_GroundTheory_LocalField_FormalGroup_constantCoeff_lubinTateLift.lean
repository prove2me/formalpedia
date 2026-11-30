-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.constantCoeff_lubinTateLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:43:45.631302+00:00
-- url     : https://prove2.me/submissions/0f254894-33e5-46b1-a02e-1a7ade5a57db

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate
import Theorems.hex_3e.hex_34.Thm_GroundTheory_LocalField_FormalGroup_coeff_eq_of_two_le_order_sub
import Theorems.hex_b4.hex_98.Thm_GroundTheory_LocalField_FormalGroup_two_le_order_lubinTateLift_sub
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
variable [Finite (IsLocalRing.ResidueField A)] (hπ : Irreducible π) {f g : PowerSeries A}
include hπ
variable {σ : Type*} [Fintype σ] (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries π g)
  (a : σ → A)
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution : constantCoeff (lubinTateLift hπ hf hg a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    coeff_eq_of_two_le_order_sub (two_le_order_lubinTateLift_sub hπ hf hg a) (by simp),
    coeff_zero_eq_constantCoeff_apply, constantCoeff_linearForm]
end GroundTheory.LocalField.FormalGroup
