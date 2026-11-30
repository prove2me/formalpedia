-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.tensorEquivOfInvertible_functor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:04:55.108973+00:00
-- url     : https://prove2.me/submissions/5d181c58-809a-48c0-9818-440ec47bb91e

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {M M' L : X.Modules} {U V : X.Opens} {s : ((preMod X).obj L).obj (op U)}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hL : IsInvertibleSheaf L) :
    (tensorEquivOfInvertible hL).functor = tensorRight L := rfl
end GroundTheory.Arith.SchemeCoh
