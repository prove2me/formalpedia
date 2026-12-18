-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14232
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:36.876282+00:00
-- url     : https://prove2.me/submissions/ed59fa2c-f321-4d96-8f52-62fa58a9d9eb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_01.hex_55.Thm_OAI_UniversalTensorSquare_sg2281
import Theorems.hex_7e.hex_61.Thm_OAI_UniversalTensorSquare_sg2959

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,3,2,2,1,1,1,1,1,1,1,1,1,1] [6,6,4,4,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2281 _root_.OAI.UniversalTensorSquare.sg2959

end UniversalTensorSquare
end
end OAI
