-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.psi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:38:09.236687+00:00
-- url     : https://prove2.me/submissions/de530174-c658-408b-a50d-5735059ed54b

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Algebra (ZMod p) k] {A : Type*}
    [CommRing A] (ζ : A) (hζ : ζ ^ p = 1) (x : k) :
    psi p k ζ hζ x = ζ ^ (Algebra.trace (ZMod p) k x).val := by
  simp [psi, AddChar.zmodChar_apply]
end DiscreteGroups.sglob.Stick
