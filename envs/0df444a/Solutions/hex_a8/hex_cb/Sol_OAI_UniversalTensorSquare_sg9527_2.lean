-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9527
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:22.119391+00:00
-- url     : https://prove2.me/submissions/5636d142-5763-4af3-8d2f-e31cdef9a25f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_06.hex_ea.Thm_OAI_UniversalTensorSquare_sg1767
import Theorems.hex_72.hex_e8.Thm_OAI_UniversalTensorSquare_sg1032

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [5,5,5,4,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1767 _root_.OAI.UniversalTensorSquare.sg1032

end UniversalTensorSquare
end
end OAI
