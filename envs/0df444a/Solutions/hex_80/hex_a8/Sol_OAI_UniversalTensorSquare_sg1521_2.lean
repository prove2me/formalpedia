-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1521
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:42.070726+00:00
-- url     : https://prove2.me/submissions/e130ba59-bf35-48d6-b29d-60a750c10543

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_84.hex_d2.Thm_OAI_UniversalTensorSquare_sg371

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,2,1,1] [3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg371

end UniversalTensorSquare
end
end OAI
