-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9862
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:29.880331+00:00
-- url     : https://prove2.me/submissions/d4d7f312-5bfd-469a-a710-ed3c0f06c771

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_d3.Thm_OAI_UniversalTensorSquare_sg2895
import Theorems.hex_c9.hex_8e.Thm_OAI_UniversalTensorSquare_sg314

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,6,4,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2895 _root_.OAI.UniversalTensorSquare.sg314

end UniversalTensorSquare
end
end OAI
