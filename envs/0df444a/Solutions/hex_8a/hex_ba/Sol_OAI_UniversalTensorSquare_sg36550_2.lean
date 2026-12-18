-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36550
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:59.877793+00:00
-- url     : https://prove2.me/submissions/aaec9adb-8faa-4004-98ba-dfea8a55e6f1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_4b.hex_8d.Thm_OAI_UniversalTensorSquare_sg20748
import Theorems.hex_02.hex_57.Thm_OAI_UniversalTensorSquare_sg16278

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,7,7,7,5,4,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20748 _root_.OAI.UniversalTensorSquare.sg16278

end UniversalTensorSquare
end
end OAI
