-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricHomotopyUniversal_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:34:41.215474+00:00
-- url     : https://prove2.me/submissions/560d60a9-51a6-44ec-8065-56ab4bbcf61e

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] (m : ℕ) :
    barycentricHomotopyUniversal R (m+1)
      = (coneLinearMap R (m + 1) (m + 1) (deltaBarycenter (m + 1))).hom
          (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1) (stdSimplexIdSingularSimplex (m + 1))
            - (barycentricSubdivisionLinearMap R (TopCat.of (Delta (m + 1))) (m + 1)).hom
                (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1)
                  (stdSimplexIdSingularSimplex (m + 1)))
            - (barycentricSubdivisionHomotopyLinearMap R (TopCat.of (Delta (m + 1))) m).hom
                ((singularBoundary R (TopCat.of (Delta (m + 1))) m).hom
                  (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1)
                    (stdSimplexIdSingularSimplex (m + 1))))) := rfl
end SphereOddDegree.AffineBarycentricSubdivision
