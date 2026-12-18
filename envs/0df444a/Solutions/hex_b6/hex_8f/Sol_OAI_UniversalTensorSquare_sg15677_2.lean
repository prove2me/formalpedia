-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15677
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:10.053829+00:00
-- url     : https://prove2.me/submissions/c5998db1-f8b9-4ee5-966b-feb8beff9a43

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_86.hex_77.Thm_OAI_UniversalTensorSquare_sg12925
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,8,2,2,1,1,1,1,1,1,1,1,1] [4,4,4,4,2,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12925 _root_.OAI.UniversalTensorSquare.sg13

end UniversalTensorSquare
end
end OAI
