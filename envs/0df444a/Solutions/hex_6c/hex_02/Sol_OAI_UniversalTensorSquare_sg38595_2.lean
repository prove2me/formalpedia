-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38595
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:50.575011+00:00
-- url     : https://prove2.me/submissions/362f7987-2ed6-4057-904f-72662b3b36cd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_20.hex_7c.Thm_OAI_UniversalTensorSquare_sg14761
import Theorems.hex_f4.hex_e7.Thm_OAI_UniversalTensorSquare_sg18284

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,7,6,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [8,7,3,2,1,1,1,1,1,1,1,1,1,1,1] [8,6,6,4,4,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg14761
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18284

end UniversalTensorSquare
end
end OAI
