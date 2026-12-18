-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18046
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:04.836241+00:00
-- url     : https://prove2.me/submissions/20556c74-3d9b-4ca0-8e23-079d2c246ce6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3b.hex_87.Thm_OAI_UniversalTensorSquare_sg3319
import Theorems.hex_65.hex_ff.Thm_OAI_UniversalTensorSquare_sg4438

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,4,3,2,1,1,1,1,1,1,1,1,1,1] [7,7,7,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3319 _root_.OAI.UniversalTensorSquare.sg4438

end UniversalTensorSquare
end
end OAI
