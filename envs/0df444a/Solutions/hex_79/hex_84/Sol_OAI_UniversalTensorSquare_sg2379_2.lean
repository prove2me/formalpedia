-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2379
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:07.540051+00:00
-- url     : https://prove2.me/submissions/2e0437b1-a897-4b06-b4c1-e340ef3b8d19

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_39.hex_33.Thm_OAI_UniversalTensorSquare_sg1000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1] [4,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg1000

end UniversalTensorSquare
end
end OAI
