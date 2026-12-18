-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7373
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:37.037543+00:00
-- url     : https://prove2.me/submissions/0f04cb64-4795-4eec-9da9-b7075d18a013

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_d3.hex_d7.Thm_OAI_UniversalTensorSquare_sg5763

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [6,3,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg5763

end UniversalTensorSquare
end
end OAI
