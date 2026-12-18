-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10680
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:53.21557+00:00
-- url     : https://prove2.me/submissions/45bb0a16-1573-4c77-b969-36006e81baff

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_a4.hex_aa.Thm_OAI_UniversalTensorSquare_sg6918

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,1,1,1,1,1,1,1,1,1,1] [6,4,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg6918

end UniversalTensorSquare
end
end OAI
