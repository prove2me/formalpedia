-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29671
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:04.499336+00:00
-- url     : https://prove2.me/submissions/cde89b0a-23c4-4971-9e26-91bea08cda5b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a3.hex_03.Thm_OAI_UniversalTensorSquare_sg8660
import Theorems.hex_f0.hex_d8.Thm_OAI_UniversalTensorSquare_sg9778

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,4,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8660 _root_.OAI.UniversalTensorSquare.sg9778

end UniversalTensorSquare
end
end OAI
