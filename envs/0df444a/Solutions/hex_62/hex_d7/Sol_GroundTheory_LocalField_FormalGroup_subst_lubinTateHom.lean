-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.subst_lubinTateHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:40:24.511103+00:00
-- url     : https://prove2.me/submissions/63fcc188-778c-49d4-8780-f5b74933e88a

import Mathlib
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Theorems.hex_d5.hex_ba.Thm_GroundTheory_LocalField_FormalGroup_subst_lubinTateLift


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
  [Finite (IsLocalRing.ResidueField A)] {π : A} (hπ : Irreducible π) {f g h : PowerSeries A}
include hπ
variable (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries π g) (hh : IsLubinTateSeries π h)
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (a : A) :
    PowerSeries.subst (lubinTateHom hπ hf hg a).toPowerSeries f =
      PowerSeries.subst g (lubinTateHom hπ hf hg a).toPowerSeries := by
  have := subst_lubinTateLift hπ hf hg (fun _ : Unit => a)
  rw [subst_substEach_unit] at this
  exact this
end GroundTheory.LocalField.FormalGroup
