-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35729
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:48.911491+00:00
-- url     : https://prove2.me/submissions/e1672709-ddfd-4fe7-b329-15ac2637dba9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_c9.Thm_OAI_UniversalTensorSquare_sg20538
import Theorems.hex_76.hex_05.Thm_OAI_UniversalTensorSquare_sg17472

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,7,6,6,6,4,4,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20538 _root_.OAI.UniversalTensorSquare.sg17472

end UniversalTensorSquare
end
end OAI
