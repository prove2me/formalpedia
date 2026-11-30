-- Prove2me | solution 1 for V7.Stage1E03.interpolationCheck_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:50.559197+00:00
-- url     : https://prove2.me/submissions/02338fa4-13e9-4788-924d-833cdece2b4e

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger

set_option autoImplicit true
open V7
open V7.Stage1E03
namespace V7.Stage1E03
theorem _root_.solution (oracle : PairOracle d) (x y : Point d) :
    interpolationCheck (oracle.observe x) (oracle.observe y) =
      exactGuardCheck .interpolation oracle x y := rfl
end V7.Stage1E03
