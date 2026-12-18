-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20906
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:31.456076+00:00
-- url     : https://prove2.me/submissions/afba2853-eed5-4f22-940d-1857ce401245

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_4f.hex_c8.Thm_OAI_UniversalTensorSquare_sg4358
import Theorems.hex_20.hex_8e.Thm_OAI_UniversalTensorSquare_sg4319

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,4,3,3,2,1,1,1,1,1,1,1,1,1] [7,7,5,5,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4358 _root_.OAI.UniversalTensorSquare.sg4319

end UniversalTensorSquare
end
end OAI
