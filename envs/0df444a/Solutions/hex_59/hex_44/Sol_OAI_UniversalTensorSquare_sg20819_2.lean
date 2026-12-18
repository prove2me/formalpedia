-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20819
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:31.507484+00:00
-- url     : https://prove2.me/submissions/6d494c14-9f07-4cc9-9243-022a0affd897

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f7.hex_de.Thm_OAI_UniversalTensorSquare_sg295
import Theorems.hex_2e.hex_16.Thm_OAI_UniversalTensorSquare_sg11427

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,8,2,2,1,1,1,1,1,1,1,1,1] [5,5,4,3,3,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg295 _root_.OAI.UniversalTensorSquare.sg11427

end UniversalTensorSquare
end
end OAI
