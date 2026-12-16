-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4488
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:26.995099+00:00
-- url     : https://prove2.me/submissions/69f6ce97-619c-4a04-9d98-c297fa879e0a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_39.hex_33.Thm_OAI_UniversalTensorSquare_sg1000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,2,1,1] [3,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg1000

end UniversalTensorSquare
end
end OAI
