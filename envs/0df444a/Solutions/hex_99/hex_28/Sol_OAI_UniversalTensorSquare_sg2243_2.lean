-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2243
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:38.752424+00:00
-- url     : https://prove2.me/submissions/2c5229e4-92c6-49b7-bf56-e18a25ab7891

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_5c.hex_b6.Thm_OAI_UniversalTensorSquare_sg880

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1] [5,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg880

end UniversalTensorSquare
end
end OAI
