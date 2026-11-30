-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.mem_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:06.686456+00:00
-- url     : https://prove2.me/submissions/31284d1a-17b5-41cd-8131-9128adb4d6e7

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
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (hε : CompleteOrthogonalIdempotents ε) (x : Amb f g q) :
    x ∈ Tor f g hε ↔ ∀ k, rL f g (x.1 k) = ∑ c, ε c * rR f g (x.2 (k + c)) := by
  show h1 f g x = h2 f g hε x ↔ _
  rw [funext_iff]; rfl
end LateralTheory.E.TorSecPf
