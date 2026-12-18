-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9856
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:29.246958+00:00
-- url     : https://prove2.me/submissions/ea78c8c3-6ac8-4812-a8a5-b4c5fee9f9aa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756
import Theorems.hex_73.hex_44.Thm_OAI_UniversalTensorSquare_sg1016

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,6,4,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1756 _root_.OAI.UniversalTensorSquare.sg1016

end UniversalTensorSquare
end
end OAI
