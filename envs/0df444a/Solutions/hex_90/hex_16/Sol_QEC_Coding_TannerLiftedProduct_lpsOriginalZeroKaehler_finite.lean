-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalZeroKaehler_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T12:38:16.593909+00:00
-- url     : https://prove2.me/submissions/5c9e7566-fe8b-42fc-b918-81e61bc4f9e3

import Definitions.hex_36.hex_d2.Def_QEC_Coding_ExpanderCodes_LPSOriginalNativeDifferentialComparison
import Definitions.hex_ca.hex_f5.Def_QEC_Coding_ExpanderCodes_LPSOriginalZeroDifferentialLattice
import Theorems.hex_f0.hex_36.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalZeroNormalization_finite
import Theorems.hex_c6.hex_4e.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalZeroChart_finiteType


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open QEC.Coding.AlgebraicGeometry
open QEC.Coding.TannerLiftedProduct
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N)
local notation "P" => Polynomial ℂ
local notation "J" => FractionRing P
local notation "K" => lpsOriginalGeneratedFunctionField N hpos
local notation "R" => lpsOriginalComplexNormalZeroChart N hpos
attribute [local instance]
  LPSOriginalLocalKaehlerFinitenessDictionary001
  LPSOriginalLocalKaehlerFinitenessDictionary002
  LPSOriginalLocalKaehlerFinitenessDictionary003
  LPSOriginalLocalKaehlerFinitenessDictionary004
  LPSOriginalLocalKaehlerFinitenessDictionary005
  LPSOriginalLocalKaehlerFinitenessDictionary006
  LPSOriginalLocalKaehlerFinitenessDictionary007
  LPSOriginalLocalKaehlerFinitenessDictionary008
  LPSOriginalLocalKaehlerFinitenessDictionary009
  LPSOriginalLocalKaehlerFinitenessDictionary010
  LPSOriginalLocalKaehlerFinitenessDictionary011
  LPSOriginalLocalKaehlerFinitenessDictionary012
  LPSOriginalLocalKaehlerFinitenessDictionary013
  LPSOriginalLocalKaehlerFinitenessDictionary014
  LPSOriginalLocalKaehlerFinitenessDictionary015
  LPSOriginalLocalKaehlerFinitenessDictionary016
  LPSOriginalLocalKaehlerFinitenessDictionary017
  LPSOriginalLocalKaehlerFinitenessDictionary018
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution : Module.Finite P (KaehlerDifferential ℂ R) := by
  let : Module.Finite P R := lpsOriginalZeroNormalization_finite N hpos
  let : Algebra.FiniteType ℂ R := lpsOriginalZeroChart_finiteType N hpos
  exact Module.Finite.trans R (KaehlerDifferential ℂ R)
end QEC.Coding.TannerLiftedProduct
