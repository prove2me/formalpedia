-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8221
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:45.101923+00:00
-- url     : https://prove2.me/submissions/5d9c1af4-66b6-45e0-8b8c-51daec67e7c7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_34.hex_50.Thm_OAI_UniversalTensorSquare_sg1499
import Theorems.hex_fc.hex_c4.Thm_OAI_UniversalTensorSquare_sg910

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1,1] [4,3,2,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1499 _root_.OAI.UniversalTensorSquare.sg910

end UniversalTensorSquare
end
end OAI
