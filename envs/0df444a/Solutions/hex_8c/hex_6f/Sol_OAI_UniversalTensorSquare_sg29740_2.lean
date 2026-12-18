-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29740
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:56.96559+00:00
-- url     : https://prove2.me/submissions/746c31ad-2a1a-45bd-9b9f-9425bdb5b119

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_b2.hex_26.Thm_OAI_UniversalTensorSquare_sg6947
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,6,4,4,2,2,1,1] := by
  have h12 : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,5,3,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6947
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8427

end UniversalTensorSquare
end
end OAI
