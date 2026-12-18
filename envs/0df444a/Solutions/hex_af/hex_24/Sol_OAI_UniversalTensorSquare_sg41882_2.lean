-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41882
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:15.354565+00:00
-- url     : https://prove2.me/submissions/f5ca9a04-f301-4ad2-9856-990f5f4412ab

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_7a.Thm_OAI_UniversalTensorSquare_sg20887
import Theorems.hex_e6.hex_98.Thm_OAI_UniversalTensorSquare_sg15933

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,6,6,5,2,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20887 _root_.OAI.UniversalTensorSquare.sg15933

end UniversalTensorSquare
end
end OAI
