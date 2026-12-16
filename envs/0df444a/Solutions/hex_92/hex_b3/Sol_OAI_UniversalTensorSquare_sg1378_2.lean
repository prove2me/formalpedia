-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1378
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:49.049475+00:00
-- url     : https://prove2.me/submissions/d1faa07d-56fd-48be-8aa1-23a7dfa1874e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_c9.hex_8e.Thm_OAI_UniversalTensorSquare_sg314

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1,1] [3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg314

end UniversalTensorSquare
end
end OAI
