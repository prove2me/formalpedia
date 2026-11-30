-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:41:22.255184+00:00
-- url     : https://prove2.me/submissions/6891970b-e09b-4064-8a24-4453f0ad5cd8

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D) (hb : 0 < W.b) :
    (W.lastRight hb : Nat) = W.c + W.b - 1 := rfl
end ColomboGeneralK2.Odd.FanMinorWindow
