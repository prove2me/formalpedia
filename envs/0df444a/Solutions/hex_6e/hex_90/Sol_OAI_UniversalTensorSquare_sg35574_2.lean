-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35574
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:30.005763+00:00
-- url     : https://prove2.me/submissions/2ee9159b-15db-43fb-b5fd-d1457377118f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_dc.Thm_OAI_UniversalTensorSquare_sg20742
import Theorems.hex_02.hex_57.Thm_OAI_UniversalTensorSquare_sg16278

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,7,7,6,6,5,5,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20742 _root_.OAI.UniversalTensorSquare.sg16278

end UniversalTensorSquare
end
end OAI
