-- Prove2me | solution 1 for HeightCancellation.G.rev_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:52.444856+00:00
-- url     : https://prove2.me/submissions/dadc7fcb-3266-4c2a-afa1-65e002ffd608

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {F : Type} [Field F] {r : ℕ}
namespace HeightCancellation.G
theorem _root_.solution (A B : Matrix (Fin r) (Fin r) F) (f g : Fin r → Fin r) :
    A.submatrix f Fin.rev * B.submatrix Fin.rev g = (A * B).submatrix f g :=
  Matrix.submatrix_mul_equiv A B f Fin.revPerm g
end HeightCancellation.G
