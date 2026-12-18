-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24333
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:24.441847+00:00
-- url     : https://prove2.me/submissions/06afd387-e470-4c25-9ff0-aa5520bf03e0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_64.hex_df.Thm_OAI_UniversalTensorSquare_sg8467
import Theorems.hex_55.hex_02.Thm_OAI_UniversalTensorSquare_sg10180

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,4,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8467 _root_.OAI.UniversalTensorSquare.sg10180

end UniversalTensorSquare
end
end OAI
