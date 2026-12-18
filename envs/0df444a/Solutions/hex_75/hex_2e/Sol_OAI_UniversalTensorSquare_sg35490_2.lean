-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35490
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:14.621068+00:00
-- url     : https://prove2.me/submissions/c5b615ab-1ee9-41a9-9c91-8c9d3a4b28a0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_28.hex_3c.Thm_OAI_UniversalTensorSquare_sg20526
import Theorems.hex_f9.hex_42.Thm_OAI_UniversalTensorSquare_sg17754

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,6,6,6,5,5,5,5,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20526 _root_.OAI.UniversalTensorSquare.sg17754

end UniversalTensorSquare
end
end OAI
