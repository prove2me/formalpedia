-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35753
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:24.308802+00:00
-- url     : https://prove2.me/submissions/073baa11-2f0a-4462-90d5-eacf739aff7f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f4.hex_f4.Thm_OAI_UniversalTensorSquare_sg20533
import Theorems.hex_f7.hex_b8.Thm_OAI_UniversalTensorSquare_sg17375

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,7,6,6,6,6,5,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20533 _root_.OAI.UniversalTensorSquare.sg17375

end UniversalTensorSquare
end
end OAI
