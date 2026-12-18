-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5757
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:02.61255+00:00
-- url     : https://prove2.me/submissions/088c7195-a418-4730-9ee5-dd39abed1776

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_18.hex_0a.Thm_OAI_UniversalTensorSquare_sg720

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,2,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [7,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg720

end UniversalTensorSquare
end
end OAI
