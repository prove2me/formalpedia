-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34454
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:15.594479+00:00
-- url     : https://prove2.me/submissions/1986d37a-5b40-4434-96d3-9bddef3f9e67

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_18.Thm_OAI_UniversalTensorSquare_sg20525
import Theorems.hex_80.hex_0e.Thm_OAI_UniversalTensorSquare_sg17310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,9,4,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20525 _root_.OAI.UniversalTensorSquare.sg17310

end UniversalTensorSquare
end
end OAI
