-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.valued_le_exp_neg_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:26:45.864495+00:00
-- url     : https://prove2.me/submissions/7ffbd4d2-9747-44d5-a522-dad3303c85f8

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Theorems.hex_59.hex_76.Thm_GroundTheory_Global_DirichletHecke_mem_adicCompletionIntegers_iff_norm_le
import Theorems.hex_e7.hex_77.Thm_GroundTheory_Global_DirichletHecke_padicRingEquiv_uniformizer
import Theorems.hex_e4.hex_bc.Thm_GroundTheory_Global_DirichletHecke_valued_uniformizer
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
set_option maxSynthPendingDepth 1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {v : HeightOneSpectrum (𝓞 ℚ)}
theorem solution (x : v.adicCompletion ℚ) (n : ℕ) :
    Valued.v x ≤ exp (-(n : ℤ)) ↔ ‖padicRingEquiv v x‖ ≤ ((prime v : ℝ) ^ n)⁻¹ := by
  set u : v.adicCompletion ℚ := (uniformizer v : v.adicCompletion ℚ)
  have hval : Valued.v (x * (u ^ n)⁻¹) = Valued.v x * exp (n : ℤ) := by
    rw [map_mul, map_inv₀, map_pow, valued_uniformizer, ← exp_nsmul, ← exp_neg]
    congr 2
    simp
  have hnorm : ‖padicRingEquiv v (x * (u ^ n)⁻¹)‖ = ‖padicRingEquiv v x‖ * (prime v : ℝ) ^ n := by
    rw [map_mul, map_inv₀, map_pow, padicRingEquiv_uniformizer, norm_mul, norm_inv, norm_pow,
      Padic.norm_p, inv_pow, inv_inv]
  have h1 := mem_adicCompletionIntegers_iff_norm_le (x * (u ^ n)⁻¹)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, hval, hnorm] at h1
  have hp : (0 : ℝ) < (prime v : ℝ) ^ n := by
    have := (Fact.out : (prime v).Prime).pos
    positivity
  have hexp : Valued.v x ≤ exp (-(n : ℤ)) ↔ Valued.v x * exp (n : ℤ) ≤ 1 := by
    have e : exp (-(n : ℤ)) * exp (n : ℤ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    constructor
    · intro h
      calc Valued.v x * exp (n : ℤ) ≤ exp (-(n : ℤ)) * exp (n : ℤ) := by gcongr
        _ = 1 := e
    · intro h
      calc Valued.v x = Valued.v x * exp (n : ℤ) * exp (-(n : ℤ)) := by
            rw [mul_assoc, mul_comm (exp _), e, mul_one]
        _ ≤ 1 * exp (-(n : ℤ)) := by gcongr
        _ = exp (-(n : ℤ)) := one_mul _
  rw [hexp, h1, inv_eq_one_div, le_div_iff₀ hp]
