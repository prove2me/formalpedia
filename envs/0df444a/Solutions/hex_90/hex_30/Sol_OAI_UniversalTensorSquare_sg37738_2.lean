-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37738
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:54.126487+00:00
-- url     : https://prove2.me/submissions/412d3d8a-5b26-41cc-aa3b-8e17770b498b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_63.hex_e5.Thm_OAI_UniversalTensorSquare_sg20535
import Theorems.hex_2a.hex_98.Thm_OAI_UniversalTensorSquare_sg17466

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,6,6,6,5,5,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20535 _root_.OAI.UniversalTensorSquare.sg17466

end UniversalTensorSquare
end
end OAI
