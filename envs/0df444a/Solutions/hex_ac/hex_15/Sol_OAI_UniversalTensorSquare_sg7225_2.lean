-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7225
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:33.20952+00:00
-- url     : https://prove2.me/submissions/7e1050f9-915b-40f2-a710-02b7098a2053

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_6a.Thm_OAI_UniversalTensorSquare_sg137
import Theorems.hex_ff.hex_72.Thm_OAI_UniversalTensorSquare_sg2371

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [7,6,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg137 _root_.OAI.UniversalTensorSquare.sg2371

end UniversalTensorSquare
end
end OAI
