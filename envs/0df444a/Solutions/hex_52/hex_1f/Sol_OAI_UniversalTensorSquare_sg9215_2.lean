-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9215
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:21.097489+00:00
-- url     : https://prove2.me/submissions/879d39eb-1256-4119-8cd1-e61ef9c9c286

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7e.hex_61.Thm_OAI_UniversalTensorSquare_sg2959
import Theorems.hex_f8.hex_31.Thm_OAI_UniversalTensorSquare_sg315

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [5,5,4,4,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2959 _root_.OAI.UniversalTensorSquare.sg315

end UniversalTensorSquare
end
end OAI
