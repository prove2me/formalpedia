-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25689
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:27.61148+00:00
-- url     : https://prove2.me/submissions/8760e105-cdcd-4084-b956-8da1e926e558

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_34.hex_ce.Thm_OAI_UniversalTensorSquare_sg8418
import Theorems.hex_ea.hex_dd.Thm_OAI_UniversalTensorSquare_sg10292

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,4,4,4,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8418 _root_.OAI.UniversalTensorSquare.sg10292

end UniversalTensorSquare
end
end OAI
