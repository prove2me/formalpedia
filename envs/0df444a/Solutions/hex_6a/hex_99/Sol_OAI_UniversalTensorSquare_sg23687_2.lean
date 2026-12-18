-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23687
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:01.553308+00:00
-- url     : https://prove2.me/submissions/672bb38f-2025-47da-99d6-c7f6f9a95e2c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_32.Thm_OAI_UniversalTensorSquare_sg4747
import Theorems.hex_ec.hex_2a.Thm_OAI_UniversalTensorSquare_sg12931

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [7,7,7,7,7,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4747 _root_.OAI.UniversalTensorSquare.sg12931

end UniversalTensorSquare
end
end OAI
