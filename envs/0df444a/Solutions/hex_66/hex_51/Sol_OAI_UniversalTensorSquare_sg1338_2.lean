-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1338
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:46.929517+00:00
-- url     : https://prove2.me/submissions/f70c0377-e2d4-40fd-80ea-6ec79fb9b1eb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7
import Theorems.hex_df.hex_bb.Thm_OAI_UniversalTensorSquare_sg262

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1,1,1,1,1] [3,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7 _root_.OAI.UniversalTensorSquare.sg262

end UniversalTensorSquare
end
end OAI
