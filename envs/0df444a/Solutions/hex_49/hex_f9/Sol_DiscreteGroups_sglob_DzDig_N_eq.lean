-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.N_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:48:27.222147+00:00
-- url     : https://prove2.me/submissions/3cb06fe6-b591-4a45-9eea-534a65959248

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Theorems.hex_06.hex_3f.Thm_DiscreteGroups_sglob_Stick_geom_sum_mul_pred


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset
namespace DiscreteGroups.sglob.DzDig
theorem _root_.solution {p n : ℕ} (hp : 2 ≤ p) : p ^ n - 1 = (p - 1) * ee p n :=
  (Stick.geom_sum_mul_pred p n hp).symm
end DiscreteGroups.sglob.DzDig
