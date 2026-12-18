-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21938
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:58:24.078278+00:00
-- url     : https://prove2.me/submissions/c6617ac1-7465-4268-88ce-32f4c92d81b6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_af.Thm_OAI_UniversalTensorSquare_sg6418
import Theorems.hex_d1.hex_7c.Thm_OAI_UniversalTensorSquare_sg6822

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,6,4,4,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6418 _root_.OAI.UniversalTensorSquare.sg6822

end UniversalTensorSquare
end
end OAI
