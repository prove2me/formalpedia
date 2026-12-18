-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37813
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:06.897666+00:00
-- url     : https://prove2.me/submissions/85b345c7-4ad7-4a45-8fc2-203becb0ebdb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_b5.Thm_OAI_UniversalTensorSquare_sg18916
import Theorems.hex_8a.hex_ce.Thm_OAI_UniversalTensorSquare_sg19709

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,7,6,6,5,5,4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18916 _root_.OAI.UniversalTensorSquare.sg19709

end UniversalTensorSquare
end
end OAI
