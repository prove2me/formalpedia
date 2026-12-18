-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16159
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:10.778158+00:00
-- url     : https://prove2.me/submissions/cc4d1777-58ac-417f-b060-419d2f5b434a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ed.hex_7e.Thm_OAI_UniversalTensorSquare_sg3337
import Theorems.hex_0e.hex_ca.Thm_OAI_UniversalTensorSquare_sg4489

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,4,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,6,6,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3337 _root_.OAI.UniversalTensorSquare.sg4489

end UniversalTensorSquare
end
end OAI
