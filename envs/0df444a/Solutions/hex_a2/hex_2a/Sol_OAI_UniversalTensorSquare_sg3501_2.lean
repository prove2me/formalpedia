-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3501
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:59.037594+00:00
-- url     : https://prove2.me/submissions/22c9f4bd-c437-4225-8403-b668c6166132

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ca.hex_9f.Thm_OAI_UniversalTensorSquare_sg306
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,3,1] [2,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg306 _root_.OAI.UniversalTensorSquare.sg178

end UniversalTensorSquare
end
end OAI
