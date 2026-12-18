-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28119
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:45.356822+00:00
-- url     : https://prove2.me/submissions/bfbc7929-9197-495d-8726-fbf3408e4f8b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_d1.hex_bd.Thm_OAI_UniversalTensorSquare_sg10494

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,4,4,4,4,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10494

end UniversalTensorSquare
end
end OAI
