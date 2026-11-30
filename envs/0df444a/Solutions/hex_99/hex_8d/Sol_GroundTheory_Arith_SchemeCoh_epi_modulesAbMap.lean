-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.epi_modulesAbMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:24:02.219829+00:00
-- url     : https://prove2.me/submissions/2780483d-507a-4eec-b906-fc9bc9ea97ae

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Theorems.hex_a3.hex_33.Thm_GroundTheory_Arith_SchemeCoh_epi_toSheaf_map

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
theorem _root_.solution {F G : X.Modules} (φ : F ⟶ G) [hφ : Epi φ] : Epi (modulesAbMap φ) :=
  @epi_toSheaf_map X F G φ hφ
end GroundTheory.Arith.SchemeCoh
