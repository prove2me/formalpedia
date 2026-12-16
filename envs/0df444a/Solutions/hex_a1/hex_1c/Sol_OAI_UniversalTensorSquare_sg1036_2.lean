-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1036
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:23.382501+00:00
-- url     : https://prove2.me/submissions/a12fe683-1383-4396-ae9e-d92f8ee1afa6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1] [3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg179

end UniversalTensorSquare
end
end OAI
