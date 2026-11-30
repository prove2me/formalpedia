-- Prove2me | solution 1 for Hadamard.OrderOne.logDeriv_weierstrass_E_one_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:54:01.411151+00:00
-- url     : https://prove2.me/submissions/040b67da-dbdb-4051-9db1-ef29b4c125f8

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_64.hex_28.Thm_Hadamard_weierstrass_E_one
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution {a x : ℂ} (ha : a ≠ 0) (hx : x ≠ a) :
    logDeriv (fun w : ℂ => weierstrass_E 1 (w / a)) x = x / (a * (x - a)) := by
  classical
  -- Expand the genus‑1 factor: `E₁(w/a) = (1 - w/a) * exp(w/a)`.
  let f₁ : ℂ → ℂ := fun w => (1 : ℂ) - w / a
  let f₂ : ℂ → ℂ := fun w => Complex.exp (w / a)
  have hE : (fun w : ℂ => weierstrass_E 1 (w / a)) = fun w => f₁ w * f₂ w := by
    funext w
    simp [f₁, f₂, weierstrass_E_one]
  have hf₁x : f₁ x ≠ 0 := by
    have hx_div : x / a ≠ 1 := by
      intro hxa
      exact hx ((div_eq_one_iff_eq ha).1 hxa)
    have hx_div' : (1 : ℂ) ≠ x / a := by
      simpa [eq_comm] using hx_div
    simpa [f₁, sub_eq_zero] using hx_div'
  have hf₂x : f₂ x ≠ 0 := by
    dsimp [f₂]
    exact Complex.exp_ne_zero (x / a)
  have hdf₁ : DifferentiableAt ℂ f₁ x := by
    have : DifferentiableAt ℂ (fun w : ℂ => w / a) x := (differentiableAt_id.div_const a)
    dsimp [f₁]
    exact this.const_sub (1 : ℂ)
  have hdf₂ : DifferentiableAt ℂ f₂ x := by
    -- `exp` composed with division by a constant.
    dsimp [f₂]
    exact (Complex.differentiable_exp).differentiableAt.comp x
      (differentiableAt_id.div_const a)
  have hlog_mul : logDeriv (fun w => f₁ w * f₂ w) x = logDeriv f₁ x + logDeriv f₂ x :=
    logDeriv_mul (x := x) hf₁x hf₂x hdf₁ hdf₂
  -- Compute `logDeriv f₂ x = 1/a`.
  have hlog_f₂ : logDeriv f₂ x = (1 : ℂ) / a := by
    have hdiv : HasDerivAt (fun w : ℂ => w / a) ((1 : ℂ) / a) x := by
      simpa using (hasDerivAt_id x).div_const a
    have hexp : HasDerivAt f₂ (Complex.exp (x / a) * ((1 : ℂ) / a)) x := by
      simpa [f₂, Function.comp_def, mul_assoc] using (Complex.hasDerivAt_exp (x / a)).comp x hdiv
    have hxexp_ne : Complex.exp (x / a) ≠ 0 := Complex.exp_ne_zero (x / a)
    have hderiv : deriv f₂ x = Complex.exp (x / a) * ((1 : ℂ) / a) := by
      exact hexp.deriv
    simp [logDeriv_apply, f₂, hderiv, hxexp_ne]
  -- Compute `logDeriv f₁ x = 1/(x-a)`.
  have hlog_f₁ : logDeriv f₁ x = (1 : ℂ) / (x - a) := by
    have hdiv : HasDerivAt (fun w : ℂ => w / a) ((1 : ℂ) / a) x := by
      simpa using (hasDerivAt_id x).div_const a
    have hf₁_deriv : deriv f₁ x = -((1 : ℂ) / a) := by
      have : HasDerivAt f₁ (-((1 : ℂ) / a)) x := by
        simpa [f₁] using (hdiv.const_sub (1 : ℂ))
      simpa using this.deriv
    have hf₁_val : f₁ x = (a - x) / a := by
      calc
        f₁ x = (1 : ℂ) - x / a := by simp [f₁]
        _ = a / a - x / a := by simp [ha]
        _ = (a - x) / a := by
          simpa using (sub_div a x a).symm
    have hax : a - x ≠ 0 := sub_ne_zero.mpr hx.symm
    calc
      logDeriv f₁ x = (-((1 : ℂ) / a)) / ((a - x) / a) := by
        simp [logDeriv_apply, hf₁_deriv, hf₁_val]
      _ = (-((1 : ℂ) / a)) * a / (a - x) := by
        simpa using (div_div_eq_mul_div (-((1 : ℂ) / a)) (a - x) a)
      _ = (-1 : ℂ) / (a - x) := by
        have hmul : (-((1 : ℂ) / a)) * a = (-1 : ℂ) := by
          -- `-(1/a) * a = -1` since `a ≠ 0`.
          simp [ha]
        -- Use `hmul` as a rewrite, avoiding fragile `simp` goals.
        rw [hmul]
      _ = (1 : ℂ) / (x - a) := by
        have hxa' : x - a ≠ 0 := sub_ne_zero.mpr hx
        field_simp [hax, hxa']
        ring
  -- Reassemble and simplify to the standard partial-fraction form.
  -- Rewrite the goal using the factorization `hE`, then substitute the computed log-derivatives.
  have hlog_mul' :
      logDeriv (fun w : ℂ => weierstrass_E 1 (w / a)) x = logDeriv f₁ x + logDeriv f₂ x := by
    simpa [hE] using hlog_mul
  rw [hlog_mul', hlog_f₁, hlog_f₂]
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr hx
  field_simp [ha, hxa]
  ring
end Hadamard.OrderOne
