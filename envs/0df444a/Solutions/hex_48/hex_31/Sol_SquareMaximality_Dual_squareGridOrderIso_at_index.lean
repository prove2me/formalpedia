-- Prove2me | solution 1 for SquareMaximality.Dual.squareGridOrderIso_at_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:27:36.874442+00:00
-- url     : https://prove2.me/submissions/4dede848-11a3-46f0-9b80-4b32736fbad5

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution {n : ℕ} (p : Fin n × Fin n) :
    (wordsOnPageOrderIso (squareGridCoord n)).toEquiv
      ⟨squareGridIndex p, squareGridIndex_lt p⟩ = p := by
  exact (wordsOnPageOrderIso (squareGridCoord n)).toEquiv.apply_symm_apply p
end SquareMaximality.Dual
