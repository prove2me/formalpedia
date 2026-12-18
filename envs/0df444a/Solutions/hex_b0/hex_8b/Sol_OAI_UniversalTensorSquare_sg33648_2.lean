-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33648
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:59.422604+00:00
-- url     : https://prove2.me/submissions/3980c830-55da-4d4b-9d5c-f0c6baa2a938

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_63.hex_e5.Thm_OAI_UniversalTensorSquare_sg20535
import Theorems.hex_93.hex_b8.Thm_OAI_UniversalTensorSquare_sg17188

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,8,8,8,4,4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20535 _root_.OAI.UniversalTensorSquare.sg17188

end UniversalTensorSquare
end
end OAI
