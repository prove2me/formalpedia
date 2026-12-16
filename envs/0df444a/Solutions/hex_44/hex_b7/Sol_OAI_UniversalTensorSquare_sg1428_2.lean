-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1428
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:51.681619+00:00
-- url     : https://prove2.me/submissions/68e35f6d-02b9-4cfa-9544-8c3b23e8a1c2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_6a.hex_8a.Thm_OAI_UniversalTensorSquare_sg562

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,1,1] [4,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg562

end UniversalTensorSquare
end
end OAI
