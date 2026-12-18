-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7657
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:02.34648+00:00
-- url     : https://prove2.me/submissions/17d8dcd3-7745-4971-923c-961c5a23d3e3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_72.hex_22.Thm_OAI_UniversalTensorSquare_sg590
import Theorems.hex_f6.hex_61.Thm_OAI_UniversalTensorSquare_sg1349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [6,6,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg590 _root_.OAI.UniversalTensorSquare.sg1349

end UniversalTensorSquare
end
end OAI
