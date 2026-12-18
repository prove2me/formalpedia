-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37828
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:07.744316+00:00
-- url     : https://prove2.me/submissions/722fa8f7-d62a-49de-a837-783863bd9bdb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_63.hex_e5.Thm_OAI_UniversalTensorSquare_sg20535
import Theorems.hex_f6.hex_6b.Thm_OAI_UniversalTensorSquare_sg17423

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,7,6,6,6,5,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20535 _root_.OAI.UniversalTensorSquare.sg17423

end UniversalTensorSquare
end
end OAI
