-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38118
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:59.290174+00:00
-- url     : https://prove2.me/submissions/75f205f7-d309-4f98-8041-c8874f0923b0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_62.hex_fc.Thm_OAI_UniversalTensorSquare_sg19618
import Theorems.hex_c3.hex_20.Thm_OAI_UniversalTensorSquare_sg19527

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,7,6,6,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19618 _root_.OAI.UniversalTensorSquare.sg19527

end UniversalTensorSquare
end
end OAI
