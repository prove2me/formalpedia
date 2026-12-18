-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42567
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:03.912778+00:00
-- url     : https://prove2.me/submissions/89abf828-2a7d-4fc7-bc70-2f759b8c61d4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_80.hex_1f.Thm_OAI_UniversalTensorSquare_sg18909
import Theorems.hex_f6.hex_a1.Thm_OAI_UniversalTensorSquare_sg20223

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,12,6,6,6,6,5,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18909 _root_.OAI.UniversalTensorSquare.sg20223

end UniversalTensorSquare
end
end OAI
