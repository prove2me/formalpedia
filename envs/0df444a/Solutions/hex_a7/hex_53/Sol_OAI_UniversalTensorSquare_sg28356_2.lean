-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28356
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:22.31747+00:00
-- url     : https://prove2.me/submissions/ffef2ce3-0e67-4ad1-96cb-f9eece3f75a1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_4e.Thm_OAI_UniversalTensorSquare_sg8494
import Theorems.hex_55.hex_02.Thm_OAI_UniversalTensorSquare_sg10180

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,5,5,4,4,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8494 _root_.OAI.UniversalTensorSquare.sg10180

end UniversalTensorSquare
end
end OAI
