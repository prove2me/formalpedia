-- Prove2me | solution 1 for crouzeixPolynomialScalarCompanionBoundaryValue_eq_boundaryPhaseTransform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:12:54.076301+00:00
-- url     : https://prove2.me/submissions/1be587fd-20eb-4321-8b4d-9ac5270a3279

import Definitions.hex_22.hex_fc.Def_Operator_Crouzeix_ProductBase
import Definitions.hex_6d.hex_2d.Def_Operator_Crouzeix_ScalarCompanionDecay
import Definitions.hex_1f.hex_29.Def_Operator_Crouzeix_ScalarCompanionPlemelj
import Definitions.hex_57.hex_80.Def_Operator_Crouzeix_ScalarCompanionPlemeljBound
import Theorems.hex_47.hex_5f.Thm_crouzeixPolynomialScalarCompanionRegularized_self_eq_boundaryPhaseTransform

set_option autoImplicit false
open Complex Set
open scoped Interval Real
theorem _root_.solution
    (Omega : SmoothJordanDomain) (p : Polynomial ℂ) (xi : ℂ) :
    crouzeixPolynomialScalarCompanionBoundaryValue Omega p xi =
      star (Polynomial.eval xi p) +
        crouzeixPolynomialBoundaryPhaseTransform Omega xi
          (p /ₘ (Polynomial.X - Polynomial.C xi)) := by
  unfold crouzeixPolynomialScalarCompanionBoundaryValue
  rw [
    crouzeixPolynomialScalarCompanionRegularized_self_eq_boundaryPhaseTransform]
