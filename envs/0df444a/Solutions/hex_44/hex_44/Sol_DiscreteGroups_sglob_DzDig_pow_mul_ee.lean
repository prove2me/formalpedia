-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.pow_mul_ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:56:44.240176+00:00
-- url     : https://prove2.me/submissions/954f6424-34b8-4de8-815e-26057ac5ef75

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Theorems.hex_49.hex_f9.Thm_DiscreteGroups_sglob_DzDig_N_eq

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
theorem _root_.solution {p n : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    p ^ i * ee p n = ee p n + (p ^ n - 1) * ee p i := by
  have h2 : p ^ i - 1 = (p - 1) * ee p i := N_eq hp
  have h3 : 0 < p ^ i := pow_pos (by omega) i
  have h4 : p ^ i = (p - 1) * ee p i + 1 := by omega
  rw [N_eq (n := n) hp, h4]
  ring
end DiscreteGroups.sglob.DzDig
