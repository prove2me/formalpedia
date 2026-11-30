-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.dsum_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:49:09.097998+00:00
-- url     : https://prove2.me/submissions/16f83f0e-2756-4c35-ae32-ca21bf175879

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Theorems.hex_b9.hex_c7.Thm_DiscreteGroups_sglob_Stick_dsum_rec
import Theorems.hex_d9.hex_57.Thm_DiscreteGroups_sglob_Stick_dsum_zero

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
theorem _root_.solution {p a : ℕ} (hp : 2 ≤ p) (ha : a < p) : dsum p a = a := by
  rw [dsum_rec hp, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, dsum_zero, add_zero]
end DiscreteGroups.sglob.Stick
