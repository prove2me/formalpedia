-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8564
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:38.537502+00:00
-- url     : https://prove2.me/submissions/b57e8df7-1f41-45c5-896e-5af9d93d3199

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2d.hex_46.Thm_OAI_UniversalTensorSquare_sg997
import Theorems.hex_31.hex_c7.Thm_OAI_UniversalTensorSquare_sg1334

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1,1] [5,3,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg997 _root_.OAI.UniversalTensorSquare.sg1334

end UniversalTensorSquare
end
end OAI
