-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16786
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:33.453891+00:00
-- url     : https://prove2.me/submissions/64162e63-7ceb-4321-9095-f07f6f0aa182

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ed.hex_7e.Thm_OAI_UniversalTensorSquare_sg3337
import Theorems.hex_8b.hex_52.Thm_OAI_UniversalTensorSquare_sg4468

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [7,7,7,5,5] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3337 _root_.OAI.UniversalTensorSquare.sg4468

end UniversalTensorSquare
end
end OAI
