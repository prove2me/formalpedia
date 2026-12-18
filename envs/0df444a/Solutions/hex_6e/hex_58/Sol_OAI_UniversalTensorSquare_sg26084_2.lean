-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26084
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:53.495108+00:00
-- url     : https://prove2.me/submissions/3d11ba2f-277b-4af7-bff0-9f9674fe097d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_7b.hex_fd.Thm_OAI_UniversalTensorSquare_sg10276

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,5,5,4,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10276

end UniversalTensorSquare
end
end OAI
