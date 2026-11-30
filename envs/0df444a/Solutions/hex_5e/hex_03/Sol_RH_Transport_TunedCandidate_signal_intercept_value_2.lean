-- Prove2me | solution 2 for RH.Transport.TunedCandidate.signal_intercept_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T23:16:59.461544+00:00
-- url     : https://prove2.me/submissions/18e1378c-e2f1-4a73-9551-8647073ed174

import Definitions.hex_76.hex_10.Def_Transport_LocalBounds
import Definitions.hex_97.hex_bb.Def_Transport_SupportedMass
import Definitions.hex_c1.hex_8d.Def_Transport_TunedCandidate
import Theorems.hex_ac.hex_ba.Thm_RH_Transport_TunedCandidate_signal_eq
import Theorems.hex_dd.hex_92.Thm_RH_Transport_Geometry_signal_eq


set_option autoImplicit false
open RH RH.Transport RH.Transport.TunedCandidate
open RH.Transport.LocalBounds
noncomputable section
namespace RH.Transport.TunedCandidate
theorem _root_.solution (s : ℝ) :
    signal s = s - 2147607 / 3125000 := by
  rw [signal_eq]
  norm_num [b]
  ring
end RH.Transport.TunedCandidate
