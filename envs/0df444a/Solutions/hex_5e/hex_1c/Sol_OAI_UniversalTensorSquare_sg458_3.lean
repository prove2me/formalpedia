-- Prove2me | solution 3 for OAI.UniversalTensorSquare.sg458
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:15.609531+00:00
-- url     : https://prove2.me/submissions/0a1e9fad-9ba1-44cf-8bad-6aa8b08f12f2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_c7.hex_9b.Thm_OAI_UniversalTensorSquare_sg88

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2,1,1,1,1] [3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg88

end UniversalTensorSquare
end
end OAI
