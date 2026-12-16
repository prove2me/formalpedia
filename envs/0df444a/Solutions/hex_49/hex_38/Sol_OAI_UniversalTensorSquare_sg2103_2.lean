-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2103
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:36.140794+00:00
-- url     : https://prove2.me/submissions/fc565b18-7bc1-4601-92dc-9b3eff2f20b5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_05.hex_db.Thm_OAI_UniversalTensorSquare_sg1175

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,1,1,1,1,1] [11,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg1175

end UniversalTensorSquare
end
end OAI
