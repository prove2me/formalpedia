-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13130
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:02.24279+00:00
-- url     : https://prove2.me/submissions/853b9dc9-f535-48c1-a311-5494a8739a59

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_5e.hex_14.Thm_OAI_UniversalTensorSquare_sg1169
import Theorems.hex_7c.hex_94.Thm_OAI_UniversalTensorSquare_sg2547

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,6,2,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [7,5] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg1169
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2547

end UniversalTensorSquare
end
end OAI
