-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4075
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:21.134002+00:00
-- url     : https://prove2.me/submissions/e029e5a8-36d1-4d49-adfe-e086f3c4a654

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d0.hex_af.Thm_OAI_UniversalTensorSquare_sg73
import Theorems.hex_87.hex_03.Thm_OAI_UniversalTensorSquare_sg778

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1] [3,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg73 _root_.OAI.UniversalTensorSquare.sg778

end UniversalTensorSquare
end
end OAI
