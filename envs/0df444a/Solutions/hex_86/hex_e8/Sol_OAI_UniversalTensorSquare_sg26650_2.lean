-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26650
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:04.018125+00:00
-- url     : https://prove2.me/submissions/d9ddf552-f059-4f51-a91f-7a87f3b8623f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_9e.Thm_OAI_UniversalTensorSquare_sg11469
import Theorems.hex_40.hex_66.Thm_OAI_UniversalTensorSquare_sg6954

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,5,3,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11469 _root_.OAI.UniversalTensorSquare.sg6954

end UniversalTensorSquare
end
end OAI
