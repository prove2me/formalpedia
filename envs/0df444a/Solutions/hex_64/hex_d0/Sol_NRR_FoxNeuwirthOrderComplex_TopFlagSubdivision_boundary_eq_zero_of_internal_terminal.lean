-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.boundary_eq_zero_of_internal_terminal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:48:55.700397+00:00
-- url     : https://prove2.me/submissions/18863b70-cb27-4428-88bd-68a6c77eab17

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
import Theorems.hex_1f.hex_fc.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_boundary_apply_eq_sum_deletionCoefficient
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
theorem _root_.solution
    (hp : Nat.Prime p)
    (hint : InternalCancellation hp)
    (hterminal : TerminalCancellation hp) :
    boundary hp = 0 := by
  funext target
  rw [boundary_apply_eq_sum_deletionCoefficient hp target]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hlast : k.1 = p - 1
  · exact hterminal target k hlast
  · exact hint target k (by
      have hklt : k.1 < (p - 2) + 2 := k.2
      have := hp.two_le
      omega)
end NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
