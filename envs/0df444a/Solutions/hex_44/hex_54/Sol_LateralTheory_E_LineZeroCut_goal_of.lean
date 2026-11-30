-- Prove2me | solution 1 for LateralTheory.E.LineZeroCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:12:18.254071+00:00
-- url     : https://prove2.me/submissions/adaf1831-4b18-4998-aafe-6e08d7bba6e4

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_1d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_LineZeroCut
import Theorems.hex_d8.hex_07.Thm_LateralTheory_E_LineZeroCut_lzNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.LineZeroCut
namespace LateralTheory.E.LineZeroCut
theorem _root_.solution (h2 : LZDescend) (h3 : LZProper) : LateralTheory.E.t_E2Cut.LineZero := by
  intro A _ _ hSH Z p hIL hZ
  obtain ⟨hH, -⟩ := hSH
  obtain ⟨L, u, l, hu, hl, rfl⟩ := hIL
  have := hl.1
  have := hZ.1
  have hne : Nonempty ↑(pullback (u ≫ l) (cpt A)) := lzNonempty A (u ≫ l) inferInstance inferInstance
  have hpre : PreconnectedSpace ↑(pullback (u ≫ l) (cpt A)) := by
    by_contra hn
    obtain ⟨Y, v, r, hr, hv, -, hY⟩ := h2 A u l hu hl.1 hn
    have hZc : ConnectedSpace Z := inferInstance
    have hYc : ConnectedSpace Y := hv.surj.connectedSpace v.continuous
    exact hY (h3 A r hr hYc)
  exact { toPreconnectedSpace := hpre, toNonempty := hne }
end LateralTheory.E.LineZeroCut
