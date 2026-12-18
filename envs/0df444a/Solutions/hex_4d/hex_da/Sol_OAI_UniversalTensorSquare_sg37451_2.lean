-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37451
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:29.872488+00:00
-- url     : https://prove2.me/submissions/e215a667-8f60-4457-a3ce-8818561f02dd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_e9.Thm_OAI_UniversalTensorSquare_sg20859
import Theorems.hex_30.hex_53.Thm_OAI_UniversalTensorSquare_sg15748

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,8,7,6,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20859 _root_.OAI.UniversalTensorSquare.sg15748

end UniversalTensorSquare
end
end OAI
