-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg590
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:17.610791+00:00
-- url     : https://prove2.me/submissions/c161fd82-34fa-4d06-99f7-d530b7222a4e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_52.hex_1e.Thm_OAI_UniversalTensorSquare_sg324

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,1,1,1,1] [2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg324

end UniversalTensorSquare
end
end OAI
