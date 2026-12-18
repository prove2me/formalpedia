-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21922
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:58:23.462966+00:00
-- url     : https://prove2.me/submissions/f5c07a29-1f68-48b4-8544-7d2c4ee3019f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_af.Thm_OAI_UniversalTensorSquare_sg6418
import Theorems.hex_bd.hex_dc.Thm_OAI_UniversalTensorSquare_sg6823

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,5,5,4,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6418 _root_.OAI.UniversalTensorSquare.sg6823

end UniversalTensorSquare
end
end OAI
