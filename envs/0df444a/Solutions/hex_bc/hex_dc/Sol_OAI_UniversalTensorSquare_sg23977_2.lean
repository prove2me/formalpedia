-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23977
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:23.857484+00:00
-- url     : https://prove2.me/submissions/f09367fb-c266-4a57-a11d-3581b882dbc1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_60.hex_e0.Thm_OAI_UniversalTensorSquare_sg8550
import Theorems.hex_a9.hex_99.Thm_OAI_UniversalTensorSquare_sg10108

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,6,5,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8550 _root_.OAI.UniversalTensorSquare.sg10108

end UniversalTensorSquare
end
end OAI
