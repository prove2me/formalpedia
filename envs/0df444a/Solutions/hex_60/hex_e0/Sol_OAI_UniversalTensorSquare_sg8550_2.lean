-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8550
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:47.085228+00:00
-- url     : https://prove2.me/submissions/69b51cd3-6bfe-40b8-b9d7-1d6b9d14968a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1,1] [4,4,3,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg998 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
