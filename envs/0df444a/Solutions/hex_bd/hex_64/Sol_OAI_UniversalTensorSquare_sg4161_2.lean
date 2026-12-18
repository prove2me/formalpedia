-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4161
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:46.716291+00:00
-- url     : https://prove2.me/submissions/58da6e03-bdf2-4251-a95f-d803cbc0f2d5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_9c.hex_80.Thm_OAI_UniversalTensorSquare_sg82

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,1,1,1,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg82

end UniversalTensorSquare
end
end OAI
