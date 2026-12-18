-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9841
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:28.013913+00:00
-- url     : https://prove2.me/submissions/96e5a9ea-59d0-4c87-9a71-ae49c2ad4509

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_b3.Thm_OAI_UniversalTensorSquare_sg1378
import Theorems.hex_19.hex_5b.Thm_OAI_UniversalTensorSquare_sg1337

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,5,5,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1378 _root_.OAI.UniversalTensorSquare.sg1337

end UniversalTensorSquare
end
end OAI
