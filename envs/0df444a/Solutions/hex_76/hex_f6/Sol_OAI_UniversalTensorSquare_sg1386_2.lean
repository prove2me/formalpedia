-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1386
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:50.795264+00:00
-- url     : https://prove2.me/submissions/1cf4a351-dcbe-4034-b902-551978e3589a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_f8.hex_31.Thm_OAI_UniversalTensorSquare_sg315

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1,1] [4,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg315

end UniversalTensorSquare
end
end OAI
