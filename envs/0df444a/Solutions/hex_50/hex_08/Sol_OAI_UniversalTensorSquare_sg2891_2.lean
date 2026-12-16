-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2891
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:02.351206+00:00
-- url     : https://prove2.me/submissions/18069056-e026-4ed9-b41c-ebba74ccb557

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1,1] [3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
