-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8986
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:39.928017+00:00
-- url     : https://prove2.me/submissions/baf8787b-fc7b-4fa3-a80d-236874cf333e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_1d.Thm_OAI_UniversalTensorSquare_sg4966
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1,1,1,1] [4,3,3,3,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4966 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI
