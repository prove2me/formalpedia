-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25491
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:28.040711+00:00
-- url     : https://prove2.me/submissions/7b2b3b8a-e0ea-4eb0-a4b9-1d8f124024e3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_a8.hex_2c.Thm_OAI_UniversalTensorSquare_sg10250

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,5,5,4,4,4,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10250

end UniversalTensorSquare
end
end OAI
