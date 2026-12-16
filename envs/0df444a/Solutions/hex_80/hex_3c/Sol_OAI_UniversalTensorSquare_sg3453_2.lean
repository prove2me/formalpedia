-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3453
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:58.972087+00:00
-- url     : https://prove2.me/submissions/da3a903f-b605-4b00-8544-e99f897c99c8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dd.hex_07.Thm_OAI_UniversalTensorSquare_sg483
import Theorems.hex_a9.hex_07.Thm_OAI_UniversalTensorSquare_sg89

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,2] [5,5,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg483 _root_.OAI.UniversalTensorSquare.sg89

end UniversalTensorSquare
end
end OAI
