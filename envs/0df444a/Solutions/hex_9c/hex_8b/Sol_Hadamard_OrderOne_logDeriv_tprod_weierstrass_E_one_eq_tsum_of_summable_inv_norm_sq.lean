-- Prove2me | solution 1 for Hadamard.OrderOne.logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:29.220075+00:00
-- url     : https://prove2.me/submissions/39da3023-2fce-43bf-afc0-85a97d3e5a93

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
import Theorems.hex_e1.hex_69.Thm_Hadamard_OrderOne_weierstrass_E_one_div_ne_zero
import Theorems.hex_5e.hex_d3.Thm_Hadamard_OrderOne_logDeriv_weierstrass_E_one_div
import Theorems.hex_11.hex_c1.Thm_Hadamard_OrderOne_summable_logDeriv_weierstrass_E_one_div_of_summable_inv_norm_sq
import Theorems.hex_e6.hex_72.Thm_Hadamard_OrderOne_tprod_weierstrass_E_one_div_ne_zero_of_summable_inv_norm_sq
import Theorems.hex_6b.hex_50.Thm_Hadamard_OrderOne_hasProdLocallyUniformlyOn_weierstrass_E_one_of_summable_inv_norm_sq
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_a6.hex_aa.Thm_Hadamard_weierstrass_E_differentiable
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
    (x : ℂ) (hx : ∀ i, x ≠ z i) :
    logDeriv (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) x =
      ∑' i : ι, x / (z i * (x - z i)) := by
  classical
  let s : Set ℂ := Set.univ
  let x0 : s := ⟨x, by simp [s]⟩
  have hf : ∀ i : ι, (fun w : ℂ => weierstrass_E 1 (w / z i)) x0 ≠ 0 := by
    intro i
    simpa using weierstrass_E_one_div_ne_zero (a := z i) (x := x) (hz0 i) (hx i)
  have hd : ∀ i : ι, DifferentiableOn ℂ (fun w : ℂ => weierstrass_E 1 (w / z i)) s := by
    intro i
    have hE : Differentiable ℂ (weierstrass_E 1) := weierstrass_E_differentiable 1
    have hdiv : Differentiable ℂ (fun w : ℂ => w / z i) := by fun_prop
    exact ((hE.comp hdiv : Differentiable ℂ (fun w : ℂ => weierstrass_E 1 (w / z i)))
      ).differentiableOn
  have hm :
      Summable fun i : ι => logDeriv (fun w : ℂ => weierstrass_E 1 (w / z i)) x0 := by
    simpa using summable_logDeriv_weierstrass_E_one_div_of_summable_inv_norm_sq
      (z := z) hz0 h x hx
  have htend :
      MultipliableLocallyUniformlyOn (fun i (w : ℂ) => weierstrass_E 1 (w / z i)) s := by
    have hprod :
        HasProdLocallyUniformlyOn (fun i (w : ℂ) => weierstrass_E 1 (w / z i))
          (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) s := by
      simpa [s] using
        hasProdLocallyUniformlyOn_weierstrass_E_one_of_summable_inv_norm_sq (z := z) hz0 h
    exact hprod.multipliableLocallyUniformlyOn
  have hnez :
      (∏' i : ι, (fun w : ℂ => weierstrass_E 1 (w / z i)) x0) ≠ 0 := by
    simpa using
      tprod_weierstrass_E_one_div_ne_zero_of_summable_inv_norm_sq (z := z) hz0 h x hx
  have hlog :=
    logDeriv_tprod_eq_tsum (ι := ι) (s := s) (hs := isOpen_univ) (x := x0)
      (hx := by simp [s]) (f := fun i (w : ℂ) => weierstrass_E 1 (w / z i))
      hf hd hm htend hnez
  -- Rewrite the RHS as the convergent partial-fraction expression.
  have hterm :
      (fun i : ι => logDeriv (fun w : ℂ => weierstrass_E 1 (w / z i)) x0) =
        (fun i : ι => x / (z i * (x - z i))) := by
    funext i
    simpa using logDeriv_weierstrass_E_one_div (a := z i) (x := x) (hz0 i) (hx i)
  simpa [s, hterm] using hlog
end Hadamard.OrderOne
