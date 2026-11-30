-- Prove2me | solution 1 for contourIntegral_mul_inv_sub_eq_two_pi_I_mul_canonicalOrientation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:32:30.091201+00:00
-- url     : https://prove2.me/submissions/ad484ba4-6b0b-4d24-85cf-7a450674e98f

import Definitions.hex_0d.hex_21.Def_Operator_Crouzeix_SmoothJordanCauchy
import Definitions.hex_bf.hex_ef.Def_Operator_Crouzeix_ScalarCauchyKernelWinding
import Mathlib.Analysis.Complex.RemovableSingularity
import Definitions.hex_a0.hex_0e.Def_Operator_Crouzeix_SmoothJordanCauchyFormula
import Theorems.hex_09.hex_6b.Thm_contourIntegral_mul_inv_sub_eq_two_pi_I_mul_of_oriented_carrier
import Theorems.hex_c3.hex_d9.Thm_SmoothJordanDomain_canonicalNormal_support_all_of_support_at
import Theorems.hex_ec.hex_48.Thm_SmoothJordanDomain_canonicalOrientation_carrier
import Theorems.hex_d9.hex_9b.Thm_SmoothJordanDomain_exists_oriented_point_canonicalOrientation
import Theorems.hex_6a.hex_fe.Thm_SmoothJordanDomain_reverseOrientation_boundaryParam
import Theorems.hex_b6.hex_a9.Thm_SmoothJordanDomain_reverseOrientation_carrier
import Theorems.hex_24.hex_2e.Thm_crouzeixPolynomialScalarCompanionBoundaryValue_zero
import Theorems.hex_80.hex_1c.Thm_crouzeixPolynomialScalarCompanionDeriv_zero
import Theorems.hex_64.hex_91.Thm_crouzeixPolynomialScalarCompanionRegularized_zero
import Theorems.hex_ff.hex_60.Thm_crouzeixPolynomialScalarCompanion_zero
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
attribute [local simp] SmoothJordanDomain.canonicalOrientation_carrier
attribute [local simp] SmoothJordanDomain.reverseOrientation_boundaryParam
attribute [local simp] SmoothJordanDomain.reverseOrientation_carrier
attribute [local simp] crouzeixPolynomialScalarCompanionBoundaryValue_zero
attribute [local simp] crouzeixPolynomialScalarCompanionDeriv_zero
attribute [local simp] crouzeixPolynomialScalarCompanionRegularized_zero
attribute [local simp] crouzeixPolynomialScalarCompanion_zero
attribute [local simp] mem_numericalRange



set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Interval Topology
theorem _root_.solution
    (Omega : SmoothJordanDomain) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f Omega.carrier)
    {z : ℂ} (hz : z ∈ Omega.carrier) :
    contourIntegral (fun sigma => f sigma * (sigma - z)⁻¹)
        Omega.canonicalOrientation.boundaryParam =
      (2 * (Real.pi : ℂ) * I) * f z := by
  let Psi := Omega.canonicalOrientation
  have hfPsi : DiffContOnCl ℂ f Psi.carrier := by
    simpa only [Psi, SmoothJordanDomain.canonicalOrientation_carrier] using hf
  have hzPsi : z ∈ Psi.carrier := by
    simpa only [Psi, SmoothJordanDomain.canonicalOrientation_carrier] using hz
  obtain ⟨c, hc, hc0⟩ := Omega.exists_oriented_point_canonicalOrientation
  have hcside : ∀ t : ℝ,
      ((starRingEnd ℂ) (-I * deriv Psi.boundaryParam t) *
        (c - Psi.boundaryParam t)).re ≤ 0 :=
    Psi.canonicalNormal_support_all_of_support_at c hc 0 hc0
  exact contourIntegral_mul_inv_sub_eq_two_pi_I_mul_of_oriented_carrier
    Psi hfPsi c hc hcside hzPsi
