-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4968
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:48.549151+00:00
-- url     : https://prove2.me/submissions/98151217-a9c3-476a-8f79-8111f17231b2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,2,2,1] [4,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg179 _root_.OAI.UniversalTensorSquare.sg915

end UniversalTensorSquare
end
end OAI
