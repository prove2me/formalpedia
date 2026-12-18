-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7958
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:39.09848+00:00
-- url     : https://prove2.me/submissions/39e42bd7-ce06-4bc8-a47f-19523e7c38fb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_f4.Thm_OAI_UniversalTensorSquare_sg275
import Theorems.hex_f2.hex_92.Thm_OAI_UniversalTensorSquare_sg1638

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [7,4,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg275 _root_.OAI.UniversalTensorSquare.sg1638

end UniversalTensorSquare
end
end OAI
