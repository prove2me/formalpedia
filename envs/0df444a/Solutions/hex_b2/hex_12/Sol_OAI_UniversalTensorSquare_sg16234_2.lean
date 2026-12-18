-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16234
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:11.390361+00:00
-- url     : https://prove2.me/submissions/98778f26-e7fd-456f-8493-db05dbe4694f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_4f.hex_7d.Thm_OAI_UniversalTensorSquare_sg3553
import Theorems.hex_c7.hex_03.Thm_OAI_UniversalTensorSquare_sg4321

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,5,5,5,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3553 _root_.OAI.UniversalTensorSquare.sg4321

end UniversalTensorSquare
end
end OAI
