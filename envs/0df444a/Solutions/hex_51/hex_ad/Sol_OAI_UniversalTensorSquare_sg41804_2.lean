-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41804
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:10.176543+00:00
-- url     : https://prove2.me/submissions/8d19e4a9-81e1-4f92-aa2d-11ce127991e1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_7a.Thm_OAI_UniversalTensorSquare_sg20887
import Theorems.hex_a6.hex_ae.Thm_OAI_UniversalTensorSquare_sg15886

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,8,6,5,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20887 _root_.OAI.UniversalTensorSquare.sg15886

end UniversalTensorSquare
end
end OAI
