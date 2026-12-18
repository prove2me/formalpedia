-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24551
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:25.764495+00:00
-- url     : https://prove2.me/submissions/bbe7bb00-9415-4ff2-8ba1-97272ffc6a67

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e7.hex_c9.Thm_OAI_UniversalTensorSquare_sg8884
import Theorems.hex_f0.hex_53.Thm_OAI_UniversalTensorSquare_sg9042

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,5,5,5,3,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8884 _root_.OAI.UniversalTensorSquare.sg9042

end UniversalTensorSquare
end
end OAI
