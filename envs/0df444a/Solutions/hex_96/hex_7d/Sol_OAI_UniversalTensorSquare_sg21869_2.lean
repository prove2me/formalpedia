-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21869
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:56.621225+00:00
-- url     : https://prove2.me/submissions/db76fec6-6502-4cea-95e0-0ac59f799493

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_48.Thm_OAI_UniversalTensorSquare_sg6310
import Theorems.hex_a0.hex_bd.Thm_OAI_UniversalTensorSquare_sg7310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,7,5,5,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6310 _root_.OAI.UniversalTensorSquare.sg7310

end UniversalTensorSquare
end
end OAI
