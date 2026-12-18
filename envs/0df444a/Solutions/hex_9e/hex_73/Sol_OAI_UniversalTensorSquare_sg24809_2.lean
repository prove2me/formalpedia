-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24809
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:06.604792+00:00
-- url     : https://prove2.me/submissions/7c6711f5-3587-433d-84e4-2177586f8660

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_9c.hex_4e.Thm_OAI_UniversalTensorSquare_sg5420
import Theorems.hex_f9.hex_6d.Thm_OAI_UniversalTensorSquare_sg6994

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,4,3,2,2,2,2,2,2,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [6,5,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg23 _root_.OAI.UniversalTensorSquare.sg5420
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6994

end UniversalTensorSquare
end
end OAI
