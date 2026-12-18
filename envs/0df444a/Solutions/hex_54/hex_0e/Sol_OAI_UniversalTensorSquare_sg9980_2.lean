-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9980
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:40.123382+00:00
-- url     : https://prove2.me/submissions/48e0b3b3-e3db-4343-8a89-15920adabd83

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_0b.Thm_OAI_UniversalTensorSquare_sg2274
import Theorems.hex_d9.hex_dd.Thm_OAI_UniversalTensorSquare_sg602

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,7,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2274 _root_.OAI.UniversalTensorSquare.sg602

end UniversalTensorSquare
end
end OAI
