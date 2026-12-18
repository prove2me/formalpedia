-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9281
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:22.342289+00:00
-- url     : https://prove2.me/submissions/4910db64-720d-46f9-a7d5-df5206db963b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_11.hex_47.Thm_OAI_UniversalTensorSquare_sg537
import Theorems.hex_79.hex_84.Thm_OAI_UniversalTensorSquare_sg2379

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,5,4,4,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg537 _root_.OAI.UniversalTensorSquare.sg2379

end UniversalTensorSquare
end
end OAI
