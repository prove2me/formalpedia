-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29604
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:52.67595+00:00
-- url     : https://prove2.me/submissions/70e26042-162d-4302-afff-7dc240f51d64

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_90.hex_42.Thm_OAI_UniversalTensorSquare_sg6119
import Theorems.hex_9f.hex_2c.Thm_OAI_UniversalTensorSquare_sg9802

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,4,3,3,3,3,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,4,4,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6119
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9802

end UniversalTensorSquare
end
end OAI
