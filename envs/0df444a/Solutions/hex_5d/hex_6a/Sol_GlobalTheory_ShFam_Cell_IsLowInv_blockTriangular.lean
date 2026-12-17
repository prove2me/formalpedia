-- Prove2me | solution 1 for GlobalTheory.ShFam.Cell.IsLowInv.blockTriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:49:23.718012+00:00
-- url     : https://prove2.me/submissions/82d2b940-7067-4d7f-aa15-cde698f12886

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_a1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsLowInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
variable {R : Type} [CommRing R] {m : ℕ}
namespace GlobalTheory.ShFam.Cell
namespace IsLowInv
theorem _root_.solution {L : Matrix (Fin m) (Fin m) R} (h : IsLowInv L) :
    L.BlockTriangular OrderDual.toDual :=
  fun i j hij => h.1 i j (OrderDual.toDual_lt_toDual.1 hij)
end IsLowInv
end GlobalTheory.ShFam.Cell
