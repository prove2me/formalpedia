-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_side
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:41.707655+00:00
-- url     : https://prove2.me/submissions/ab7dbb9a-9592-45fa-b6dc-422f731386ae

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D) :
    W.leftOneFan.side = .left := rfl
end ColomboGeneralK2.Odd.FanMinorWindow
