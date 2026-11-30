-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.two_le_order_lubinTateLift_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:59:15.961152+00:00
-- url     : https://prove2.me/submissions/816342b6-7509-4868-ab0d-cc10832cd951

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate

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
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
variable [Finite (IsLocalRing.ResidueField A)] (hπ : Irreducible π) {f g : PowerSeries A}
include hπ
variable {σ : Type*} [Fintype σ] (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries π g)
  (a : σ → A)
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution :
    (2 : ℕ∞) ≤ order (lubinTateLift hπ hf hg a - sum₂ a) :=
  (existsUnique_subst_eq_linearForm hπ hf hg a).exists.choose_spec.1
end GroundTheory.LocalField.FormalGroup
