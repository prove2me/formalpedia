-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:33.22114+00:00
-- url     : https://prove2.me/submissions/fad49674-0c3c-45dd-9523-33cc74126fc4

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Theorems.hex_d3.hex_2d.Thm_DiscreteGroups_sglob_DzDig_shift_mod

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
theorem _root_.solution {M e r b : ℕ} (he : 0 < e) (hr : r < M * e) (hb : b < M) :
    (r + b * e) % (M * e) + M * e * (if M - b ≤ r / e then 1 else 0) = r + b * e := by
  rw [shift_mod he hr]
  have hq : r / e < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hr)
  have h1 := Nat.div_add_mod r e
  split_ifs with h
  · obtain ⟨D, hD⟩ : ∃ D, r / e + b = D + M := ⟨r / e + b - M, by omega⟩
    have hm : (r / e + b) % M = D := by
      rw [hD, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    conv_rhs => rw [← h1]
    calc D * e + r % e + M * e * 1 = (D + M) * e + r % e := by ring
      _ = (r / e + b) * e + r % e := by rw [hD]
      _ = e * (r / e) + r % e + b * e := by ring
  · have hm : (r / e + b) % M = r / e + b := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    conv_rhs => rw [← h1]
    ring
end DiscreteGroups.sglob.DzDig
