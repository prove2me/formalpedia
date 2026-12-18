-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34174
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:56.52763+00:00
-- url     : https://prove2.me/submissions/cfe643de-5adc-46d6-90dd-082d8531fe44

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a6.hex_97.Thm_OAI_UniversalTensorSquare_sg18917
import Theorems.hex_78.hex_a1.Thm_OAI_UniversalTensorSquare_sg19651

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,6,4,4,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18917 _root_.OAI.UniversalTensorSquare.sg19651

end UniversalTensorSquare
end
end OAI
