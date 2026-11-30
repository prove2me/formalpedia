-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.lubinTateIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:35:57.209726+00:00
-- url     : https://prove2.me/submissions/ba9087b9-cbb9-4090-aeb6-64f23ce3ea67

import Mathlib
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup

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
theorem _root_.solution (u : Aˣ) : (lubinTateIso hπ hf hg u).hom = lubinTateHom hπ hf hg u :=
  rfl
end GroundTheory.LocalField.FormalGroup
