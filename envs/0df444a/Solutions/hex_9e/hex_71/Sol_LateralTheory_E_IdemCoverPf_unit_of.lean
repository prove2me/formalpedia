-- Prove2me | solution 1 for LateralTheory.E.IdemCoverPf.unit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:43:17.986811+00:00
-- url     : https://prove2.me/submissions/b52d1284-d32d-44d4-ba26-3632473a8ef7

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open LateralTheory LateralTheory.E LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
variable {C}
variable (r : Ideal (D C)) [r.IsPrime]
local notation "L" => Localization.AtPrime r
namespace LateralTheory.E.IdemCoverPf
theorem _root_.solution (x : D C) (hx : x ∉ r) : IsUnit (algebraMap (D C) L x) :=
  IsLocalization.map_units L (⟨x, hx⟩ : r.primeCompl)
end LateralTheory.E.IdemCoverPf
