-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6222
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:43.879668+00:00
-- url     : https://prove2.me/submissions/c79bfdfc-deeb-41f1-bc78-9fe1d4b1bdf3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_fe.Thm_OAI_UniversalTensorSquare_sg595
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1] [5,5,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg595 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
