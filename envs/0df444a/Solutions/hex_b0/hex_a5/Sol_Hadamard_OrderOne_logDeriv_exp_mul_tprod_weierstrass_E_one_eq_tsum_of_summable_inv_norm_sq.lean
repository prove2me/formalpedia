-- Prove2me | solution 1 for Hadamard.OrderOne.logDeriv_exp_mul_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:28:07.562224+00:00
-- url     : https://prove2.me/submissions/aaef58d0-857e-4250-b4ea-9493feced3f7

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
import Theorems.hex_e6.hex_72.Thm_Hadamard_OrderOne_tprod_weierstrass_E_one_div_ne_zero_of_summable_inv_norm_sq
import Theorems.hex_9c.hex_8b.Thm_Hadamard_OrderOne_logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq
import Theorems.hex_f7.hex_4b.Thm_Hadamard_OrderOne_differentiableOn_tprod_weierstrass_E_one_of_summable_inv_norm_sq
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ 2))
    (x : ℂ) (hx : ∀ i, x ≠ z i) (a b : ℂ) :
    logDeriv
        (fun w : ℂ =>
          Complex.exp (a * w + b) * ∏' i : ι, weierstrass_E 1 (w / z i)) x =
      a + ∑' i : ι, x / (z i * (x - z i)) := by
  have hprod_ne : (∏' i : ι, weierstrass_E 1 (x / z i)) ≠ 0 :=
    tprod_weierstrass_E_one_div_ne_zero_of_summable_inv_norm_sq (z := z) hz0 h x hx
  have hexp_ne : Complex.exp (a * x + b) ≠ 0 := Complex.exp_ne_zero (a * x + b)
  have hdexp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (a * w + b)) x := by
    fun_prop
  have hdprod : DifferentiableAt ℂ (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) x := by
    have hdiff :
        DifferentiableOn ℂ (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) (Set.univ : Set ℂ) :=
      differentiableOn_tprod_weierstrass_E_one_of_summable_inv_norm_sq (z := z) hz0 h
    have hwithin :
        DifferentiableWithinAt ℂ (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) Set.univ x :=
      hdiff x (by simp)
    exact (differentiableWithinAt_univ.1 hwithin)
  have hlog_mul :
      logDeriv
          (fun w : ℂ => Complex.exp (a * w + b) * ∏' i : ι, weierstrass_E 1 (w / z i)) x =
        logDeriv (fun w : ℂ => Complex.exp (a * w + b)) x +
          logDeriv (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) x := by
    -- `logDeriv` of a product is a sum, as long as both factors are nonzero at `x`.
    exact logDeriv_mul (x := x) (f := fun w : ℂ => Complex.exp (a * w + b))
      (g := fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) hexp_ne hprod_ne hdexp hdprod
  have hlog_exp : logDeriv (fun w : ℂ => Complex.exp (a * w + b)) x = a := by
    have hlin : HasDerivAt (fun w : ℂ => a * w + b) a x := by
      simpa [mul_comm, add_comm, add_left_comm, add_assoc]
        using (hasDerivAt_const_mul a (x := x)).add_const b
    have hexp : HasDerivAt (fun w : ℂ => Complex.exp (a * w + b)) (Complex.exp (a * x + b) * a) x :=
      (Complex.hasDerivAt_exp (a * x + b)).comp x hlin
    have hderiv : deriv (fun w : ℂ => Complex.exp (a * w + b)) x = Complex.exp (a * x + b) * a := by
      simpa using hexp.deriv
    simp [logDeriv_apply, hderiv, hexp_ne]
  have hlog_prod :
      logDeriv (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) x =
        ∑' i : ι, x / (z i * (x - z i)) :=
    logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq (z := z) hz0 h x hx
  -- Combine the pieces.
  simp [hlog_mul, hlog_exp, hlog_prod]
end Hadamard.OrderOne
