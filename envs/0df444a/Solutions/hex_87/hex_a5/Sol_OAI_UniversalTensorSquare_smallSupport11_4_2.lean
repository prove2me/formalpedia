-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport11_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:32.577322+00:00
-- url     : https://prove2.me/submissions/bf6e531a-c267-491e-9e42-65975b89d79b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_c4.hex_e7.Thm_OAI_UniversalTensorSquare_sg287

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,3,1] [5,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg287

end UniversalTensorSquare
end
end OAI
