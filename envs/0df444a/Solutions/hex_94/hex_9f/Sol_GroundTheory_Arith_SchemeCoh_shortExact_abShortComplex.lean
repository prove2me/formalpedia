-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.shortExact_abShortComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:11.845729+00:00
-- url     : https://prove2.me/submissions/b02b0c40-daa4-4287-af15-7e24a62240e9

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Theorems.hex_6a.hex_28.Thm_GroundTheory_Arith_SchemeCoh_shortExact_map_toSheaf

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (abShortComplex S).ShortExact :=
  shortExact_map_toSheaf (S := S) hS
end GroundTheory.Arith.SchemeCoh
