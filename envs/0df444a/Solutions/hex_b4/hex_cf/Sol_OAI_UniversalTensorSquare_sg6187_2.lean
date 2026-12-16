-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6187
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:43.653296+00:00
-- url     : https://prove2.me/submissions/90ea3306-ed8c-4423-bba7-295012248521

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1] [4,3,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg587 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
