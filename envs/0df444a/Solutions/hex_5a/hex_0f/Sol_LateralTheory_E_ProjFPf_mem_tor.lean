-- Prove2me | solution 1 for LateralTheory.E.ProjFPf.mem_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:28:24.082385+00:00
-- url     : https://prove2.me/submissions/835a1705-1200-4b1d-9415-2baae75c6e96

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Definitions.hex_d4.hex_99.Def_Development_EtaleCohomology_EtaleSheaves_ProjFPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf LateralTheory.E.TorEtPf
open LateralTheory LateralTheory.E LateralTheory.E.ProjFPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] (f g : S)
namespace LateralTheory.E.ProjFPf
theorem _root_.solution {ε : ZMod q → Localization.Away (f * g)} (hε : CompleteOrthogonalIdempotents ε) (p : Amb f g q) :
    p ∈ Tor f g hε ↔ ∀ k, rL f g (p.1 k) = twist hε (fun j => rR f g (p.2 j)) k :=
  funext_iff
end LateralTheory.E.ProjFPf
