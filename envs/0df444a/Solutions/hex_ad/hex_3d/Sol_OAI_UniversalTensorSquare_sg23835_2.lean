-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23835
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:35.052344+00:00
-- url     : https://prove2.me/submissions/7a232cc8-4c13-40ab-b088-ba485a3c13ac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_7e.hex_fc.Thm_OAI_UniversalTensorSquare_sg9835

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,5,5,5,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9835

end UniversalTensorSquare
end
end OAI
