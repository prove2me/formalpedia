-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9195
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:21.136492+00:00
-- url     : https://prove2.me/submissions/706ef020-e471-4a66-892c-8f73c1fe2027

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_a7.Thm_OAI_UniversalTensorSquare_sg2297
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [5,4,4,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2297 _root_.OAI.UniversalTensorSquare.sg587

end UniversalTensorSquare
end
end OAI
