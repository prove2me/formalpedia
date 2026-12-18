-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7765
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:15.448666+00:00
-- url     : https://prove2.me/submissions/c775794e-dfa0-4791-bfdc-d7128858912f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_13.hex_f1.Thm_OAI_UniversalTensorSquare_sg909
import Theorems.hex_13.hex_6f.Thm_OAI_UniversalTensorSquare_sg1002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [8,6,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg909 _root_.OAI.UniversalTensorSquare.sg1002

end UniversalTensorSquare
end
end OAI
