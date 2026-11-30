-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.divisorSeq_epi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:46:09.814144+00:00
-- url     : https://prove2.me/submissions/4f95899f-7a17-4a96-a8b6-5f9e43f7061f

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_45.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHFlasque
import Definitions.hex_a5.hex_8a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves
import Theorems.hex_68.hex_e5.Thm_GroundTheory_Arith_SchemeCoh_constToQuot_isLocallySurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X] (D : WeilDivisor X)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hX : topologicalKrullDim X ≤ 1) : Epi (divisorSeq D).g :=
  (TopCat.Sheaf.isLocallySurjective_iff_epi (constToQuot D)).mp
    (constToQuot_isLocallySurjective D hX)
end GroundTheory.Arith.SchemeCoh
