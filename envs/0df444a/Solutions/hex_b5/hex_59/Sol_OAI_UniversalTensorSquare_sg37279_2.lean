-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37279
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:26.855512+00:00
-- url     : https://prove2.me/submissions/fed01fec-e7a0-4e7c-9095-524924161311

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_c0.Thm_OAI_UniversalTensorSquare_sg20510
import Theorems.hex_1f.hex_05.Thm_OAI_UniversalTensorSquare_sg17391

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,7,7,5,4,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20510 _root_.OAI.UniversalTensorSquare.sg17391

end UniversalTensorSquare
end
end OAI
