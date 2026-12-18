-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19651
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:46.980824+00:00
-- url     : https://prove2.me/submissions/aa435df5-aae1-416b-b18c-b7440553f0d9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_c0.hex_c3.Thm_OAI_UniversalTensorSquare_sg14328

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [7,7,7,5,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg14328

end UniversalTensorSquare
end
end OAI
