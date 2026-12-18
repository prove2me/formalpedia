-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7717
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:03.946216+00:00
-- url     : https://prove2.me/submissions/adda58c7-66ad-4fa3-9f63-b6b198e9f60f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_78.Thm_OAI_UniversalTensorSquare_sg899
import Theorems.hex_b1.hex_63.Thm_OAI_UniversalTensorSquare_sg1015

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [7,7,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg899 _root_.OAI.UniversalTensorSquare.sg1015

end UniversalTensorSquare
end
end OAI
