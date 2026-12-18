-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32453
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:36.870984+00:00
-- url     : https://prove2.me/submissions/4a3128ad-83af-43f7-8e38-39e742334308

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_5c.Thm_OAI_UniversalTensorSquare_sg20511
import Theorems.hex_65.hex_b8.Thm_OAI_UniversalTensorSquare_sg17213

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,9,9,3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20511 _root_.OAI.UniversalTensorSquare.sg17213

end UniversalTensorSquare
end
end OAI
