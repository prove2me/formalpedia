-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39317
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:59.583481+00:00
-- url     : https://prove2.me/submissions/f06288d4-a125-419b-8714-b1a2be91d11d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_7e.hex_4a.Thm_OAI_UniversalTensorSquare_sg17735

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,7,6,5,3,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17735

end UniversalTensorSquare
end
end OAI
