-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23333
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:34.953029+00:00
-- url     : https://prove2.me/submissions/1ec27dc5-648f-4573-89b6-049500596e75

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_f6.Thm_OAI_UniversalTensorSquare_sg6150
import Theorems.hex_ab.hex_d5.Thm_OAI_UniversalTensorSquare_sg7696

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,4,4,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6150 _root_.OAI.UniversalTensorSquare.sg7696

end UniversalTensorSquare
end
end OAI
