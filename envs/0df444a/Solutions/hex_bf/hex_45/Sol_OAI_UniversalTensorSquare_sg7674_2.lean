-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7674
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:02.398396+00:00
-- url     : https://prove2.me/submissions/fcc504b0-6e07-4415-82a4-da57c814814c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_20.hex_3f.Thm_OAI_UniversalTensorSquare_sg6244

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [7,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6244

end UniversalTensorSquare
end
end OAI
