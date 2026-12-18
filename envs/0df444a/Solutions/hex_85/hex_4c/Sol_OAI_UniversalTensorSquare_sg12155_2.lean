-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12155
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:17.594007+00:00
-- url     : https://prove2.me/submissions/4488ee02-ac48-40a4-97fd-de385d19cb0f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_7c.hex_94.Thm_OAI_UniversalTensorSquare_sg2547

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,6,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,2,1,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg2547

end UniversalTensorSquare
end
end OAI
