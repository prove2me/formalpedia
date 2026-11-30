-- Prove2me | solution 1 for LateralTheory.E.CechFiltPf.Piece_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:56.702154+00:00
-- url     : https://prove2.me/submissions/2ac19006-6ae5-4b9e-84b0-9c8d686518d4

import Definitions.hex_c1.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_CechLevel
import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.CechFiltPf
universe u v
namespace LateralTheory.E.CechFiltPf
theorem _root_.solution (hD : DiscLvl) (hS : ShiftLvl) : Piece := by
  intro R _ F E₀ E g p n h
  exact hS R F g p n (hD R F _ _ h)
end LateralTheory.E.CechFiltPf
