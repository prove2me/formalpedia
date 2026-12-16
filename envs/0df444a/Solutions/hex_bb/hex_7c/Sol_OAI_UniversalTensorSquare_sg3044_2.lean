-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3044
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:22.31301+00:00
-- url     : https://prove2.me/submissions/509527ed-00f8-4af3-b9a6-2a9e3c52327f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg1038

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [5,5,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg1038

end UniversalTensorSquare
end
end OAI
