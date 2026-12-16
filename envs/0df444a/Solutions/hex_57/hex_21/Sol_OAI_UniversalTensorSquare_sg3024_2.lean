-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3024
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:21.103186+00:00
-- url     : https://prove2.me/submissions/7e19619b-4f27-4e0a-b7de-94ae60bc674d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_b0.Thm_OAI_UniversalTensorSquare_sg615
import Theorems.hex_9a.hex_bf.Thm_OAI_UniversalTensorSquare_sg34

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [4,4,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg615 _root_.OAI.UniversalTensorSquare.sg34

end UniversalTensorSquare
end
end OAI
