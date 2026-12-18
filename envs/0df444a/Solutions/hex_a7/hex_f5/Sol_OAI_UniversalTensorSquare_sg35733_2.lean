-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35733
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:49.14475+00:00
-- url     : https://prove2.me/submissions/9670523c-f80c-4462-89e8-4c2b74491278

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_c9.Thm_OAI_UniversalTensorSquare_sg20538
import Theorems.hex_2a.hex_98.Thm_OAI_UniversalTensorSquare_sg17466

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,7,6,6,6,5,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20538 _root_.OAI.UniversalTensorSquare.sg17466

end UniversalTensorSquare
end
end OAI
