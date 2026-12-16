-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg82
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:27:15.007584+00:00
-- url     : https://prove2.me/submissions/368c015b-a723-4692-a8a6-83499b2784a5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2,1] [5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg5

end UniversalTensorSquare
end
end OAI
