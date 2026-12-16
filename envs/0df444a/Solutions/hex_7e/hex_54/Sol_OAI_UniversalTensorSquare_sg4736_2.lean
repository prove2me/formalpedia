-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4736
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:51.844672+00:00
-- url     : https://prove2.me/submissions/6f0393b2-df19-415a-b3eb-dad30a62d943

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e3.hex_c2.Thm_OAI_UniversalTensorSquare_sg1682
import Theorems.hex_f4.hex_ff.Thm_OAI_UniversalTensorSquare_sg33

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,3,3,2,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1682 _root_.OAI.UniversalTensorSquare.sg33

end UniversalTensorSquare
end
end OAI
