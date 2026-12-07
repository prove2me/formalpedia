-- Prove2me | solution 2 for Formalism.DivisionValues.FinitelyNonzeroLinear.form_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:43:43.227311+00:00
-- url     : https://prove2.me/submissions/72e15d4f-6c16-49c8-ac5f-42d63a1f1029

import Mathlib
import Definitions.hex_74.hex_18.Def_Formalism_QuotientMetricDivisors_EigenRatHermLcv
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.DivisionValues
open Formalism.DivisionValues.FinitelyNonzeroLinear
variable {n : ℕ} {Hc : Matrix (Fin n) (Fin n) ℂ}
theorem solution (c : ℂ) (u v : Fin n → ℂ) :
    star (c • u) ⬝ᵥ Hc *ᵥ v = starRingEnd ℂ c * (star u ⬝ᵥ Hc *ᵥ v) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
