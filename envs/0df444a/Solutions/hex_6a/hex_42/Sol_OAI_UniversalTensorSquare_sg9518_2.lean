-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9518
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:21.872644+00:00
-- url     : https://prove2.me/submissions/66fc066e-23d8-48a7-91b3-8a3edca03e1f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6d.hex_5a.Thm_OAI_UniversalTensorSquare_sg1765
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [5,5,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1765 _root_.OAI.UniversalTensorSquare.sg1033

end UniversalTensorSquare
end
end OAI
