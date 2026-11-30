-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.rR_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:08.790802+00:00
-- url     : https://prove2.me/submissions/e153b96f-8525-4424-8214-88db5d495c0c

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
theorem _root_.solution (a : S) : rR f g (algebraMap S _ a) = algebraMap S _ a :=
  IsLocalization.Away.awayToAwayLeft_eq g f a
end LateralTheory.E.TorSecPf
