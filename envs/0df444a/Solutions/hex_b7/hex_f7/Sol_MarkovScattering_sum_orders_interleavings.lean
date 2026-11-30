-- Prove2me | solution 1 for MarkovScattering.sum_orders_interleavings
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:16:56.177135+00:00
-- url     : https://prove2.me/submissions/640fb875-7391-4275-ac61-da50007cb188

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Theorems.hex_ab.hex_43.Thm_MarkovScattering_filters_of_orders
import Theorems.hex_d9.hex_d3.Thm_MarkovScattering_orders_union_eq

open scoped BigOperators

namespace MarkovScattering

variable {V K : Type*} [DecidableEq V]

end MarkovScattering

set_option autoImplicit false

open MarkovScattering
open scoped BigOperators
open MarkovScattering
variable {V K : Type*} [DecidableEq V]
theorem solution [AddCommMonoid K] (f : List V → K)
    (A B : Finset V) (hAB : Disjoint A B) :
    (∑ l ∈ orders (A ∪ B), f l) =
      ∑ u ∈ orders A, ∑ v ∈ orders B, ∑ l ∈ shuffles u v, f l := by
  conv_lhs => rw [orders_union_eq A B hAB]
  rw [Finset.sum_biUnion, Finset.sum_product]
  intro uv huv uw huw hne
  rw [Function.onFun, Finset.disjoint_left]
  intro l hl hw
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  obtain ⟨hu', hv'⟩ := Finset.mem_product.mp huw
  obtain ⟨hleft, hright⟩ := filters_of_orders A B hAB hu hv hl
  obtain ⟨hleft', hright'⟩ := filters_of_orders A B hAB hu' hv' hw
  exact hne (Prod.ext (hleft.symm.trans hleft') (hright.symm.trans hright'))
