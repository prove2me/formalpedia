-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9976
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:39.716912+00:00
-- url     : https://prove2.me/submissions/a9814811-2a28-4f8a-863c-700c6ae8a4e1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756
import Theorems.hex_e6.hex_41.Thm_OAI_UniversalTensorSquare_sg1023

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,7,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1756 _root_.OAI.UniversalTensorSquare.sg1023

end UniversalTensorSquare
end
end OAI
