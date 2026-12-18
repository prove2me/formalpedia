-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21737
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:50.626727+00:00
-- url     : https://prove2.me/submissions/dce097a4-2adb-4d03-a6ac-6b324811d1d3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fe.hex_ea.Thm_OAI_UniversalTensorSquare_sg6309
import Theorems.hex_01.hex_0c.Thm_OAI_UniversalTensorSquare_sg7350

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,6,5,5,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6309 _root_.OAI.UniversalTensorSquare.sg7350

end UniversalTensorSquare
end
end OAI
