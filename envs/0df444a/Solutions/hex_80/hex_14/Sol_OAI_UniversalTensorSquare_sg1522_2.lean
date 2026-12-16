-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1522
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:42.007865+00:00
-- url     : https://prove2.me/submissions/c51f3201-a9c3-473d-b6ce-84b5ce2838c9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_60.hex_4c.Thm_OAI_UniversalTensorSquare_sg372

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,2,1,1] [3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg372

end UniversalTensorSquare
end
end OAI
