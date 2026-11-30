-- Prove2me | solution 1 for crouzeixPolynomialScalarCompanionRegularized_sub_C_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:10:51.933971+00:00
-- url     : https://prove2.me/submissions/446a9555-d53e-4369-a041-05bf998018f3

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
    (Omega : SmoothJordanDomain) (p : Polynomial ℂ) (xi z : ℂ) :
    crouzeixPolynomialScalarCompanionRegularized Omega
        (p - Polynomial.C (Polynomial.eval xi p)) xi z =
      crouzeixPolynomialScalarCompanionRegularized Omega p xi z := by
  simpa only [sub_eq_add_neg, ← Polynomial.C_neg] using
    (crouzeixPolynomialScalarCompanionRegularized_add_C
      Omega p (-Polynomial.eval xi p) xi z)
