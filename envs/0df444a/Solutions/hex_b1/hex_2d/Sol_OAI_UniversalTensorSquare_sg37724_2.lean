-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37724
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:53.505078+00:00
-- url     : https://prove2.me/submissions/bb0f39e6-c03b-4e3f-9f41-339b5d1901e1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_63.hex_e5.Thm_OAI_UniversalTensorSquare_sg20535
import Theorems.hex_d8.hex_6c.Thm_OAI_UniversalTensorSquare_sg17480

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,6,6,5,5,4,4,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20535 _root_.OAI.UniversalTensorSquare.sg17480

end UniversalTensorSquare
end
end OAI
