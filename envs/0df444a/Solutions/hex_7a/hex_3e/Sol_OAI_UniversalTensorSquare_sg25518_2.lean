-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25518
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:28.978412+00:00
-- url     : https://prove2.me/submissions/46ca0a3a-10b1-4e9e-87b5-4a6c3c0ef8dd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_9d.Thm_OAI_UniversalTensorSquare_sg8532
import Theorems.hex_0a.hex_f3.Thm_OAI_UniversalTensorSquare_sg10100

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,5,5,5,5,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8532 _root_.OAI.UniversalTensorSquare.sg10100

end UniversalTensorSquare
end
end OAI
