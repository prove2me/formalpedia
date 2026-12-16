-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg778
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:22.183034+00:00
-- url     : https://prove2.me/submissions/0e425c9c-9487-4d63-97eb-99bec88ea726

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_bf.Thm_OAI_UniversalTensorSquare_sg34
import Theorems.hex_41.hex_d4.Thm_OAI_UniversalTensorSquare_sg35

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,1,1,1,1] [5,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg34 _root_.OAI.UniversalTensorSquare.sg35

end UniversalTensorSquare
end
end OAI
