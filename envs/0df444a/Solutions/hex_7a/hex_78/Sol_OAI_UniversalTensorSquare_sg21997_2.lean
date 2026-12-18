-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21997
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:15.462532+00:00
-- url     : https://prove2.me/submissions/cd8ca38f-cb92-47d3-b15b-91fa54518e4a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_42.Thm_OAI_UniversalTensorSquare_sg6154
import Theorems.hex_ab.hex_d5.Thm_OAI_UniversalTensorSquare_sg7696

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,7,4,4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6154 _root_.OAI.UniversalTensorSquare.sg7696

end UniversalTensorSquare
end
end OAI
