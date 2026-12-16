-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6443
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:31.954819+00:00
-- url     : https://prove2.me/submissions/cf2c7375-f181-4893-a3be-b17ae470a21f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_6a.Thm_OAI_UniversalTensorSquare_sg137
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1] [5,4,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg137 _root_.OAI.UniversalTensorSquare.sg1754

end UniversalTensorSquare
end
end OAI
