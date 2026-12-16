-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6310
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:31.166168+00:00
-- url     : https://prove2.me/submissions/6bee3d7c-a3c8-4a75-9b83-a49c1ee7c66b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0d.hex_58.Thm_OAI_UniversalTensorSquare_sg841
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1] [4,3,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg841 _root_.OAI.UniversalTensorSquare.sg587

end UniversalTensorSquare
end
end OAI
