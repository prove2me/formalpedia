-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.coe_sum_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:36.202849+00:00
-- url     : https://prove2.me/submissions/d45a323b-42b8-41ed-a42f-4e5be0e05657

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
  (hε : CompleteOrthogonalIdempotents ε)
include hε
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (t : ZMod q → Tor f g hε) : ((∑ k, t k : Tor f g hε) : Amb f g q) = ∑ k, (t k : Amb f g q) :=
  map_sum (Tor f g hε).subtype _ _
end LateralTheory.E.TorSecPf
