-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13171
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:54.599703+00:00
-- url     : https://prove2.me/submissions/8e06171b-aef6-45a3-a8db-f2a30674a0db

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_92.Thm_OAI_UniversalTensorSquare_sg1638
import Theorems.hex_e4.hex_0e.Thm_OAI_UniversalTensorSquare_sg2550

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,6,6,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1638 _root_.OAI.UniversalTensorSquare.sg2550

end UniversalTensorSquare
end
end OAI
