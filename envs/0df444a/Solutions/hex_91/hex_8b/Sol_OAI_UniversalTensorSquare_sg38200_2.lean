-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38200
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:10.618589+00:00
-- url     : https://prove2.me/submissions/7da390a7-8872-478f-968a-50ac5abb15a6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_c7.Thm_OAI_UniversalTensorSquare_sg20716
import Theorems.hex_61.hex_63.Thm_OAI_UniversalTensorSquare_sg16279

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,7,7,7,5,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20716 _root_.OAI.UniversalTensorSquare.sg16279

end UniversalTensorSquare
end
end OAI
