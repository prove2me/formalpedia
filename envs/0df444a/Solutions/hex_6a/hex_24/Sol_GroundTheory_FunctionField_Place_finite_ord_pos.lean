-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.finite_ord_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:57:52.177307+00:00
-- url     : https://prove2.me/submissions/653547c1-5bca-42a0-aac2-b4c9f420f9ef

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Theorems.hex_ac.hex_a7.Thm_GroundTheory_FunctionField_Place_sum_ord_mul_deg_le
import Theorems.hex_e5.hex_8a.Thm_GroundTheory_FunctionField_Place_deg_pos
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_8f.hex_4c.Thm_GroundTheory_FunctionField_Place_ord_eq_zero_of_isAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution (x : K) : {v : Place k K | 0 < v.ord x}.Finite := by
  classical
  by_cases hx0 : x = 0
  · convert Set.finite_empty
    ext v
    simp [hx0]
  by_cases halg : IsAlgebraic k x
  · convert Set.finite_empty
    ext v
    simp [v.ord_eq_zero_of_isAlgebraic halg hx0]
  by_contra hinf
  obtain ⟨S, hSsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
    (Module.finrank (IntermediateField.adjoin k {x}) K + 1)
  have h := sum_ord_mul_deg_le halg S fun v hv => hSsub hv
  have h2 : S.card ≤ ∑ v ∈ S, (v.ord x).toNat * v.deg := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    have h1 : 1 ≤ (v.ord x).toNat := by have := hSsub hv; simp only [Set.mem_ofPred_eq] at this; omega
    have h2 := v.deg_pos
    nlinarith
  omega
end GroundTheory.FunctionField.Place
