-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25616
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:47.000045+00:00
-- url     : https://prove2.me/submissions/35e59327-1d8f-4fa6-9749-d18345a5ae6f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_bf.hex_4b.Thm_OAI_UniversalTensorSquare_sg10298

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,5,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10298

end UniversalTensorSquare
end
end OAI
