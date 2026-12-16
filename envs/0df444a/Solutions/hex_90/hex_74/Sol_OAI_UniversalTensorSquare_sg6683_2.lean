-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6683
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:53.299531+00:00
-- url     : https://prove2.me/submissions/95b8a485-e14d-4200-b550-0567d6ac8366

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67
import Theorems.hex_04.hex_04.Thm_OAI_UniversalTensorSquare_sg3008

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2,1,1,1,1,1,1,1] [5,5,4,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg67 _root_.OAI.UniversalTensorSquare.sg3008

end UniversalTensorSquare
end
end OAI
