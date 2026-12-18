-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41062
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:31:00.129965+00:00
-- url     : https://prove2.me/submissions/4e9852b9-7cd8-4162-84c9-75fcce17ab58

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_9c.hex_9b.Thm_OAI_UniversalTensorSquare_sg20633
import Theorems.hex_52.hex_53.Thm_OAI_UniversalTensorSquare_sg13691

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,8,7,7,5,3,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [8,4,3,3,3,3,3,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12 _root_.OAI.UniversalTensorSquare.sg20633
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13691

end UniversalTensorSquare
end
end OAI
