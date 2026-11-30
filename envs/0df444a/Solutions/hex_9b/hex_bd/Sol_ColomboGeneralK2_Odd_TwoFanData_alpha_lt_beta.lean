-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.alpha_lt_beta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:05.793024+00:00
-- url     : https://prove2.me/submissions/5743090e-ff31-43cf-886e-041561b49521

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
namespace TwoFanData
theorem _root_.solution {m : Nat} (D : TwoFanData m) (j : Fin m) :
    D.alpha j < D.beta j :=
  D.merge.paired j
end TwoFanData
end ColomboGeneralK2.Odd
