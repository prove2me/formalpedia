-- Prove2me | solution 1 for SphereOddDegree.cupPowZMod2_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:31:39.620134+00:00
-- url     : https://prove2.me/submissions/53dfe293-8b25-490b-a4cb-84b3a11aa11f

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct

set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
namespace SphereOddDegree
theorem _root_.solution {X : TopCat.{0}} (a : cohomologyZMod2 X 1) :
    cupPowZMod2 a 0 = oneZMod2 X := rfl
end SphereOddDegree
