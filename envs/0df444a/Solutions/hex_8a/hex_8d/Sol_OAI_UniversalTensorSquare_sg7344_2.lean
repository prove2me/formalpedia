-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7344
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:35:04.849485+00:00
-- url     : https://prove2.me/submissions/1a3386ce-1742-48d6-8af4-5193ca220936

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f9.hex_30.Thm_OAI_UniversalTensorSquare_sg377
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [5,5,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg377 _root_.OAI.UniversalTensorSquare.sg1756

end UniversalTensorSquare
end
end OAI
