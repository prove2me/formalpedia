-- Prove2me | solution 1 for QseriesFormalization.Ch10.conjAtom_even_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:26:27.07141+00:00
-- url     : https://prove2.me/submissions/943d1c8d-d321-4141-ac20-3e794809e48a

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (k t : Int) :
    Even (2 * t) ∧ Even (2 * k) := by
  constructor
  · exact ⟨t, by ring⟩
  · exact ⟨k, by ring⟩
end QseriesFormalization.Ch10
