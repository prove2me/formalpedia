-- Prove2me | solution 1 for NRR.OrbitRepresentativeData.exists_ne_zero_of_orbitSum_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:20.756152+00:00
-- url     : https://prove2.me/submissions/f3b347a1-cb0a-47bd-a931-9a56dca5ad4b

import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
import Definitions.hex_56.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitRepresentatives

set_option autoImplicit true
open NRR
open scoped BigOperators
open NRR.OrbitRepresentativeData
variable {G X R : Type*}
  [Group G] [MulAction G X] [Fintype G] [Fintype X]
  [DecidableEq X] [CommRing R]
namespace NRR.OrbitRepresentativeData
theorem _root_.solution
    (D : OrbitRepresentativeData G X) (f : X → R)
    (h : D.orbitSum f ≠ 0) :
    ∃ x ∈ D.representatives, f x ≠ 0 := by
  classical
  by_contra hzero
  push Not at hzero
  apply h
  rw [orbitSum]
  exact Finset.sum_eq_zero hzero
end NRR.OrbitRepresentativeData
