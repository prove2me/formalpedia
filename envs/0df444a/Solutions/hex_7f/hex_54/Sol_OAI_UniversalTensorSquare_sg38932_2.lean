-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38932
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:03.596752+00:00
-- url     : https://prove2.me/submissions/d4964cb5-a8db-4cf1-9ad1-918b49e7c161

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_2b.hex_a9.Thm_OAI_UniversalTensorSquare_sg17550

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,6,5,5,5,5,5,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17550

end UniversalTensorSquare
end
end OAI
