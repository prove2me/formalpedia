-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35808
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:26.799485+00:00
-- url     : https://prove2.me/submissions/8bbfcdc2-7a64-4724-9c8c-04e6a2671a08

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_28.hex_3c.Thm_OAI_UniversalTensorSquare_sg20526
import Theorems.hex_3a.hex_c6.Thm_OAI_UniversalTensorSquare_sg17428

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,7,7,6,6,6,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20526 _root_.OAI.UniversalTensorSquare.sg17428

end UniversalTensorSquare
end
end OAI
