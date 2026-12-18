-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25222
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:27.096912+00:00
-- url     : https://prove2.me/submissions/dd07e68c-7e8a-4b97-9059-fe5b8c9807da

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_13.hex_ed.Thm_OAI_UniversalTensorSquare_sg8400
import Theorems.hex_d0.hex_d9.Thm_OAI_UniversalTensorSquare_sg10601

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,5,5,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8400 _root_.OAI.UniversalTensorSquare.sg10601

end UniversalTensorSquare
end
end OAI
