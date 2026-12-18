-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13316
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:55.155365+00:00
-- url     : https://prove2.me/submissions/1e0b5ca0-af44-4bf2-b0ff-ffe3e4128acf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ce.hex_cd.Thm_OAI_UniversalTensorSquare_sg86
import Theorems.hex_e1.hex_bf.Thm_OAI_UniversalTensorSquare_sg6872

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [8,6,2,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg86 _root_.OAI.UniversalTensorSquare.sg6872

end UniversalTensorSquare
end
end OAI
