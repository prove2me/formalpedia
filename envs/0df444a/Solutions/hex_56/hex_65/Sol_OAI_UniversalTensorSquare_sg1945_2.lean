-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1945
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:58.2014+00:00
-- url     : https://prove2.me/submissions/6ab80dbd-8ff0-4552-89d7-9b8987f763ad

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,1,1,1,1] [4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
