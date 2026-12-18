-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33061
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:11.778331+00:00
-- url     : https://prove2.me/submissions/108d6000-f3da-422a-96b1-017187def9dc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9c.hex_9b.Thm_OAI_UniversalTensorSquare_sg20633
import Theorems.hex_e4.hex_71.Thm_OAI_UniversalTensorSquare_sg16731

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,9,9,3,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20633 _root_.OAI.UniversalTensorSquare.sg16731

end UniversalTensorSquare
end
end OAI
