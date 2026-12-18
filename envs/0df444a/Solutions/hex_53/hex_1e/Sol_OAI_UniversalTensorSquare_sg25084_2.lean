-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25084
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:36:47.710382+00:00
-- url     : https://prove2.me/submissions/fba91dc7-384d-4016-98a8-b062aea64782

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_df.hex_53.Thm_OAI_UniversalTensorSquare_sg5500
import Theorems.hex_76.hex_ef.Thm_OAI_UniversalTensorSquare_sg9240

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,2,2,2,2,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [10,5,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg5500
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9240

end UniversalTensorSquare
end
end OAI
