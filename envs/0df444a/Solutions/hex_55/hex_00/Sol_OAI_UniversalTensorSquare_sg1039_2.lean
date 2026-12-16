-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1039
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:23.545514+00:00
-- url     : https://prove2.me/submissions/71bce13d-24a5-4fe3-a6c3-4eebc7a61de2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_bc.hex_b5.Thm_OAI_UniversalTensorSquare_sg180

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1] [3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg180

end UniversalTensorSquare
end
end OAI
