-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14364
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:37.677591+00:00
-- url     : https://prove2.me/submissions/624e7c4f-fe3e-461a-9ef2-25e11f1ce079

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_d3.Thm_OAI_UniversalTensorSquare_sg2895
import Theorems.hex_93.hex_a7.Thm_OAI_UniversalTensorSquare_sg2297

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,2,2,1,1,1,1,1,1,1,1,1,1] [7,7,5,5,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2895 _root_.OAI.UniversalTensorSquare.sg2297

end UniversalTensorSquare
end
end OAI
