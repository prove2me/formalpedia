-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.Simplex.refinedPoint_vertex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:31:14.405259+00:00
-- url     : https://prove2.me/submissions/5b07c2fa-6edb-46ef-993d-71f68f78d4f8

import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts

set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex.Simplex
variable (s : Simplex p (p - 1))
namespace NRR.FoxNeuwirthOrderComplex.Simplex
theorem _root_.solution
    (N : Nat) (rho : RefinementWord p N) (i : Fin p) :
    s.refinedPoint N rho
        (StandardSimplex.ofDelta (stdSimplex.vertex (S := Real)
          (Fin.cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero
            (by intro h; subst p; exact Fin.elim0 i))).symm i))) =
      s.refinedVertex N rho i := by
  rfl
end NRR.FoxNeuwirthOrderComplex.Simplex
