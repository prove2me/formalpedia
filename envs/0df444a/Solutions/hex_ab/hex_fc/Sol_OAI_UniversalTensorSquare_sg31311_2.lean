-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31311
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:52.265958+00:00
-- url     : https://prove2.me/submissions/0e8ac6dd-303b-4ab4-8fe6-30bcd41e70c4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_c9.hex_c6.Thm_OAI_UniversalTensorSquare_sg9845

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,5,4,4,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9845

end UniversalTensorSquare
end
end OAI
