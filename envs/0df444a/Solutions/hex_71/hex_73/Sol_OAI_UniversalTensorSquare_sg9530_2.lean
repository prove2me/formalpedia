-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9530
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:22.745394+00:00
-- url     : https://prove2.me/submissions/a20d059f-b52d-4f81-81bf-4ffe95aace9c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5f.hex_49.Thm_OAI_UniversalTensorSquare_sg2724
import Theorems.hex_53.hex_06.Thm_OAI_UniversalTensorSquare_sg373

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [5,5,5,5,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2724 _root_.OAI.UniversalTensorSquare.sg373

end UniversalTensorSquare
end
end OAI
