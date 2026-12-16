-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4099
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:23.220143+00:00
-- url     : https://prove2.me/submissions/dbce113d-43e6-4ff0-9f5d-134d9fefc790

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67
import Theorems.hex_9f.hex_5c.Thm_OAI_UniversalTensorSquare_sg776

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1] [6,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg67 _root_.OAI.UniversalTensorSquare.sg776

end UniversalTensorSquare
end
end OAI
