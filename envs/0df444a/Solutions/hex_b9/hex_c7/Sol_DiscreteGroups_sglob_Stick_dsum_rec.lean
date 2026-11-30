-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.dsum_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:37:56.762599+00:00
-- url     : https://prove2.me/submissions/bc29bb27-3c17-4a2f-a538-13eb7a1316b3

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : dsum p a = a % p + dsum p (a / p) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [dsum]
  · unfold dsum
    rw [Nat.digits_def' (by omega) ha, List.sum_cons]
end DiscreteGroups.sglob.Stick
