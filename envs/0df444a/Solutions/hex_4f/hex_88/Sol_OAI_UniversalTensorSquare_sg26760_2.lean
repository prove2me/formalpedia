-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26760
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:41.645501+00:00
-- url     : https://prove2.me/submissions/2d3e7b08-6af1-4cd2-b54d-bb3600e480e7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_46.hex_39.Thm_OAI_UniversalTensorSquare_sg6563
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_41.hex_01.Thm_OAI_UniversalTensorSquare_sg6394

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,7,3,3,2,2,2] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1,1,1] [6,6,4,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6563 _root_.OAI.UniversalTensorSquare.sg10
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6394

end UniversalTensorSquare
end
end OAI
