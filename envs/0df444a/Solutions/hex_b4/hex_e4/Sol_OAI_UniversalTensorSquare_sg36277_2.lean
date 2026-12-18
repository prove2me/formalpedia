-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36277
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:47.831541+00:00
-- url     : https://prove2.me/submissions/7c9700f0-d371-41e9-ac0d-094af5b44fd3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_fc.hex_8a.Thm_OAI_UniversalTensorSquare_sg17839

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,8,3,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17839

end UniversalTensorSquare
end
end OAI
