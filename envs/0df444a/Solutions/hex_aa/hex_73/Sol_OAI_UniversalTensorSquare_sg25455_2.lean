-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25455
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:11.636124+00:00
-- url     : https://prove2.me/submissions/6d63eedd-abd3-4889-825c-f341449be159

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_34.hex_ce.Thm_OAI_UniversalTensorSquare_sg8418
import Theorems.hex_ef.hex_a4.Thm_OAI_UniversalTensorSquare_sg10264

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,4,4,4,4,4,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8418 _root_.OAI.UniversalTensorSquare.sg10264

end UniversalTensorSquare
end
end OAI
