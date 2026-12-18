-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25005
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:00.247241+00:00
-- url     : https://prove2.me/submissions/84c26005-a1f4-4dde-b0ca-5333fd2a5727

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_e2.hex_4d.Thm_OAI_UniversalTensorSquare_sg9697

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,6,5,5,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9697

end UniversalTensorSquare
end
end OAI
