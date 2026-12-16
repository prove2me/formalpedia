-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1947
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:58.269232+00:00
-- url     : https://prove2.me/submissions/eeed1980-b16a-4fca-a4c7-5b4d50354693

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_39.hex_33.Thm_OAI_UniversalTensorSquare_sg1000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,1,1,1,1] [4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg1000

end UniversalTensorSquare
end
end OAI
