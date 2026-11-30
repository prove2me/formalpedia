-- Prove2me | solution 1 for crouzeixPolynomialScalarCompanionBoundaryValue_add_C
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:27:43.795496+00:00
-- url     : https://prove2.me/submissions/e7a055ea-83aa-4958-97d3-714ddaeda8c1

import Definitions.hex_68.hex_f2.Def_Operator_Crouzeix_ScalarCompanionBoundary
import Mathlib.Algebra.Polynomial.FieldDivision
import Definitions.hex_1f.hex_29.Def_Operator_Crouzeix_ScalarCompanionPlemelj
import Theorems.hex_4a.hex_22.Thm_crouzeixPolynomialScalarCompanionRegularized_add_C
import Theorems.hex_64.hex_91.Thm_crouzeixPolynomialScalarCompanionRegularized_zero
import Theorems.hex_80.hex_1c.Thm_crouzeixPolynomialScalarCompanionDeriv_zero
import Theorems.hex_ff.hex_60.Thm_crouzeixPolynomialScalarCompanion_zero
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
attribute [local simp] crouzeixPolynomialScalarCompanionDeriv_zero
attribute [local simp] crouzeixPolynomialScalarCompanion_zero
attribute [local simp] mem_numericalRange


attribute [local simp] crouzeixPolynomialScalarCompanionRegularized_zero

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Interval Real
theorem _root_.solution
    (Omega : SmoothJordanDomain) (p : Polynomial ℂ) (a xi : ℂ) :
    crouzeixPolynomialScalarCompanionBoundaryValue Omega
        (p + Polynomial.C a) xi =
      star a + crouzeixPolynomialScalarCompanionBoundaryValue Omega p xi := by
  unfold crouzeixPolynomialScalarCompanionBoundaryValue
  rw [crouzeixPolynomialScalarCompanionRegularized_add_C]
  simp only [Polynomial.eval_add, Polynomial.eval_C, star_add]
  ring
