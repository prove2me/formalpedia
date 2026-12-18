-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22940
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:12.837583+00:00
-- url     : https://prove2.me/submissions/dc92c325-c550-490f-a44b-87526eb3a796

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_a1.Thm_OAI_UniversalTensorSquare_sg14307
import Theorems.hex_53.hex_1a.Thm_OAI_UniversalTensorSquare_sg1814

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,6,4,2,2,2,2,2,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14307 _root_.OAI.UniversalTensorSquare.sg1814

end UniversalTensorSquare
end
end OAI
