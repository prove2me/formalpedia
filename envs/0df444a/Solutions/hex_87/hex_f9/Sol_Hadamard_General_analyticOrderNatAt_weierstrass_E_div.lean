-- Prove2me | solution 1 for Hadamard.General.analyticOrderNatAt_weierstrass_E_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:34.297482+00:00
-- url     : https://prove2.me/submissions/1a125313-0448-4020-b5cc-3dc23146e057

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_fa.hex_25.Thm_Hadamard_ZeroSetMultiplicity_zWithMultiplicity_mk
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_0a.hex_b3.Thm_Hadamard_weierstrass_E_analyticOrderAt_one
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution {p : ℕ} {a : ℂ} (ha : a ≠ 0) :
    analyticOrderNatAt (fun s : ℂ => weierstrass_E p (s / a)) a = 1 := by
  classical
  -- The "inner" map `g(s) := s / a` is analytic with `g a = 1` and `deriv g a = 1/a ≠ 0`.
  let g : ℂ → ℂ := fun s => s / a
  have hg_diff : Differentiable ℂ g := by fun_prop
  have hg_analytic : AnalyticAt ℂ g a := (hg_diff.analyticAt a)
  have hg_val : g a = 1 := by
    simp [g, div_self ha]
  -- `deriv g = (1 : ℂ) / a`, so it is nonzero because `a ≠ 0`.
  have hg_deriv : deriv g a = 1 / a := by
    have : HasDerivAt g (1 / a) a := by
      have : HasDerivAt (fun s : ℂ => s / a) ((1 : ℂ) / a) a := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id a).mul_const (a⁻¹)
      exact this
    exact this.deriv
  have hg_deriv_ne : deriv g a ≠ 0 := by
    rw [hg_deriv]
    exact one_div_ne_zero ha
  -- Composition transports the analytic order from `g a = 1` back to `a`.
  have hcomp :
      analyticOrderAt (weierstrass_E p ∘ g) a =
        analyticOrderAt (weierstrass_E p) (g a) :=
    analyticOrderAt_comp_of_deriv_ne_zero (f := weierstrass_E p) (g := g)
      (z₀ := a) hg_analytic hg_deriv_ne
  have hE_order : analyticOrderAt (weierstrass_E p) (1 : ℂ) = 1 :=
    Hadamard.weierstrass_E_analyticOrderAt_one p
  have horder :
      analyticOrderAt (fun s : ℂ => weierstrass_E p (s / a)) a = 1 := by
    rw [← hE_order, ← hg_val]
    exact hcomp
  unfold analyticOrderNatAt
  rw [horder]
  rfl
end Hadamard.General
