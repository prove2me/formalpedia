-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7575
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:21.428502+00:00
-- url     : https://prove2.me/submissions/abeabcbc-d7bb-4e5a-b038-5fa16a38eb58

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_47.Thm_OAI_UniversalTensorSquare_sg889
import Theorems.hex_e0.hex_43.Thm_OAI_UniversalTensorSquare_sg1006

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [5,5,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg889 _root_.OAI.UniversalTensorSquare.sg1006

end UniversalTensorSquare
end
end OAI
