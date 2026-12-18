-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26571
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:18.515007+00:00
-- url     : https://prove2.me/submissions/93b465dd-3e30-447c-b21c-c0262c16e784

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2d.hex_82.Thm_OAI_UniversalTensorSquare_sg12686
import Theorems.hex_bf.hex_35.Thm_OAI_UniversalTensorSquare_sg5261

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,3,3,2,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12686 _root_.OAI.UniversalTensorSquare.sg5261

end UniversalTensorSquare
end
end OAI
