-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg749
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:19.686541+00:00
-- url     : https://prove2.me/submissions/6c53a23b-7727-4b91-8d54-a30ce46ccc7b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1e.hex_99.Thm_OAI_UniversalTensorSquare_sg48
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2,1,1,1,1,1] [6,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg48 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI
