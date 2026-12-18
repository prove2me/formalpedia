-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38930
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:03.392413+00:00
-- url     : https://prove2.me/submissions/37bb6bc1-7e43-40af-b35d-8b0bb5658bfa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_f2.Thm_OAI_UniversalTensorSquare_sg20814
import Theorems.hex_d4.hex_ae.Thm_OAI_UniversalTensorSquare_sg16165

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,6,5,5,5,5,5,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20814 _root_.OAI.UniversalTensorSquare.sg16165

end UniversalTensorSquare
end
end OAI
