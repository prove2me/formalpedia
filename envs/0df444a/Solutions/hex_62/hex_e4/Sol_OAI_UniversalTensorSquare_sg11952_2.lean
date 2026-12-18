-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11952
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:46.996325+00:00
-- url     : https://prove2.me/submissions/8667010c-e007-4634-884f-91dbf1c9c189

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_b4.Thm_OAI_UniversalTensorSquare_sg808
import Theorems.hex_e4.hex_0e.Thm_OAI_UniversalTensorSquare_sg2550

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,4,4,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg808 _root_.OAI.UniversalTensorSquare.sg2550

end UniversalTensorSquare
end
end OAI
