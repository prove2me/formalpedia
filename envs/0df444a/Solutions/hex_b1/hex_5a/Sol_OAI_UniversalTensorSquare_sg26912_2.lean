-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26912
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:41.415849+00:00
-- url     : https://prove2.me/submissions/40f08c92-2e4c-4665-a792-571d65cda52b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg8867
import Theorems.hex_f0.hex_53.Thm_OAI_UniversalTensorSquare_sg9042

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,6,3,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8867 _root_.OAI.UniversalTensorSquare.sg9042

end UniversalTensorSquare
end
end OAI
