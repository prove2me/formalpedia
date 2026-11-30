-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField.pointNumberField_of_framed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:51.941325+00:00
-- url     : https://prove2.me/submissions/a7da0ef8-0632-429c-8a64-fe4e85e443b7

import Mathlib
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
theorem _root_.solution (h : FramedPointNumberField Xo c) : PointNumberField Xo c := by
  obtain ⟨L, _, _, hL, ⟨y⟩⟩ := h
  exact ⟨L, inferInstance, inferInstance, hL, y.x, y.x_over⟩
end GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
