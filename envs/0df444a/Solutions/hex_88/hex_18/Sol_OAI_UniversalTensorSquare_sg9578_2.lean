-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9578
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:54.078008+00:00
-- url     : https://prove2.me/submissions/1e0c6974-9ddb-4703-9999-db3e36f0ad54

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_73.hex_2e.Thm_OAI_UniversalTensorSquare_sg520
import Theorems.hex_80.hex_f9.Thm_OAI_UniversalTensorSquare_sg2407

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,5,5,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg520 _root_.OAI.UniversalTensorSquare.sg2407

end UniversalTensorSquare
end
end OAI
