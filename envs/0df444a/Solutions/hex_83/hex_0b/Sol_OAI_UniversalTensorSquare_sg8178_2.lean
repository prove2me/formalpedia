-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8178
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:45.127436+00:00
-- url     : https://prove2.me/submissions/7fb270da-060b-4bd1-a7a2-87c41d97ca71

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_78.Thm_OAI_UniversalTensorSquare_sg20
import Theorems.hex_32.hex_1d.Thm_OAI_UniversalTensorSquare_sg4966

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,1,1,1,1,1,1,1,1,1,1] [7,2,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20 _root_.OAI.UniversalTensorSquare.sg4966

end UniversalTensorSquare
end
end OAI
