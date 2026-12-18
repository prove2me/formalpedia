-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39303
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:59.425659+00:00
-- url     : https://prove2.me/submissions/d505b7a5-3507-4f60-a477-6bda91a484a7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_30.hex_d6.Thm_OAI_UniversalTensorSquare_sg18913
import Theorems.hex_dc.hex_dc.Thm_OAI_UniversalTensorSquare_sg20310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,7,6,4,4,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18913 _root_.OAI.UniversalTensorSquare.sg20310

end UniversalTensorSquare
end
end OAI
