-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29668
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:03.983123+00:00
-- url     : https://prove2.me/submissions/1ac5936b-1be2-4396-b603-2475b1302dfe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_ac.hex_03.Thm_OAI_UniversalTensorSquare_sg10489

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,4,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10489

end UniversalTensorSquare
end
end OAI
