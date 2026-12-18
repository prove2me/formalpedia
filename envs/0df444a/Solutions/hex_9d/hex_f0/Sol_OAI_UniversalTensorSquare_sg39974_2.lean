-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39974
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:10.198491+00:00
-- url     : https://prove2.me/submissions/ad563991-8fa0-489a-98f4-dfa6e1ed5952

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640
import Theorems.hex_64.hex_fc.Thm_OAI_UniversalTensorSquare_sg16763

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,9,8,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20640 _root_.OAI.UniversalTensorSquare.sg16763

end UniversalTensorSquare
end
end OAI
