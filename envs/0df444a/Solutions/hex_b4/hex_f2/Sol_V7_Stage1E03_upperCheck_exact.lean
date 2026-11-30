-- Prove2me | solution 1 for V7.Stage1E03.upperCheck_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:37.326945+00:00
-- url     : https://prove2.me/submissions/17ee740a-8bd4-4ad0-bdc3-3dba409b9e3b

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger

set_option autoImplicit true
open V7
open V7.Stage1E03
namespace V7.Stage1E03
theorem _root_.solution (oracle : PairOracle d) (x y : Point d) :
    upperCheck (oracle.observe x) (oracle.observe y) =
      exactGuardCheck .upperModel oracle x y := rfl
end V7.Stage1E03
