-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16230
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:11.055762+00:00
-- url     : https://prove2.me/submissions/d618c5cf-6c17-4eda-8df9-9d81aeb4df72

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_4f.hex_7d.Thm_OAI_UniversalTensorSquare_sg3553
import Theorems.hex_20.hex_8e.Thm_OAI_UniversalTensorSquare_sg4319

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,5,5,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3553 _root_.OAI.UniversalTensorSquare.sg4319

end UniversalTensorSquare
end
end OAI
