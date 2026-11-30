-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.valuation_aeval_sub_coeff_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:46:53.367563+00:00
-- url     : https://prove2.me/submissions/dbc61a94-bcff-4a92-9325-6b2604117d2e

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Theorems.hex_cd.hex_3d.Thm_P2M_GroundTheory_FunctionField_Place_valuation_aeval_le_one__e9c953212819
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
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
theorem _root_.solution (v : Place k K) {x : K} (hx : v.valuation x ≤ 1)
    (p : k[X]) : v.valuation (aeval x p - algebraMap k K (p.coeff 0)) ≤ v.valuation x := by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := p)
  have h : aeval x p - algebraMap k K (p.coeff 0) = x * aeval x q := by
    have := congrArg (aeval x) hq
    simpa only [map_sub, map_mul, aeval_C, aeval_X] using this
  rw [h, map_mul]
  exact mul_le_of_le_one_right' (v.valuation_aeval_le_one' hx q)
end GroundTheory.FunctionField.Place
