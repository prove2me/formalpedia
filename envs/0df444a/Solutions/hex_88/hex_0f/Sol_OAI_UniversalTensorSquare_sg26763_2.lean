-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26763
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:27.324476+00:00
-- url     : https://prove2.me/submissions/d23e55b6-6955-4bd4-aa19-5fee85656387

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_f3.Thm_OAI_UniversalTensorSquare_sg8726
import Theorems.hex_71.hex_73.Thm_OAI_UniversalTensorSquare_sg9530

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,7,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8726 _root_.OAI.UniversalTensorSquare.sg9530

end UniversalTensorSquare
end
end OAI
