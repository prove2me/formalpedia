-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2702
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:05.411944+00:00
-- url     : https://prove2.me/submissions/d5ac7b00-b127-4b6c-b645-15206f3bd6b5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e3.hex_fc.Thm_OAI_UniversalTensorSquare_sg107
import Theorems.hex_9f.hex_a9.Thm_OAI_UniversalTensorSquare_sg238

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,2,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg107 _root_.OAI.UniversalTensorSquare.sg238

end UniversalTensorSquare
end
end OAI
