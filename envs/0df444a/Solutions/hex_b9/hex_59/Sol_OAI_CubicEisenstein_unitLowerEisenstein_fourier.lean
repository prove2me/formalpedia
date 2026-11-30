-- Prove2me | solution 1 for OAI.CubicEisenstein.unitLowerEisenstein_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T06:36:52.132594+00:00
-- url     : https://prove2.me/submissions/1201d996-f5cc-49d0-85fb-b12d5e508b0d

import Definitions.hex_09.hex_20.Def_OAI_NumberTheory_DirichletL_Eisenstein_ConjugateCuspProfiles
import Definitions.hex_06.hex_c6.Def_OAI_NumberTheory_DirichletL_Eisenstein_CuspDilation
import Definitions.hex_ce.hex_25.Def_OAI_NumberTheory_DirichletL_Cusp_ResiduesModThree
import Theorems.hex_fa.hex_47.Thm_OAI_CubicEisenstein_hasSum_unitLowerIntegrals
import Theorems.hex_88.hex_91.Thm_OAI_CubicEisenstein_unitDenominator_integral_formula
import Theorems.hex_57.hex_d9.Thm_OAI_CubicEisenstein_SubexponentialBesselCoefficients_summable
import Theorems.hex_38.hex_b5.Thm_OAI_CubicEisenstein_unitCuspArithmeticSeries_eq


set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
open scoped Classical MatrixGroups
open Filter MeasureTheory
open scoped BigOperators Classical
open OAI.CubicEisenstein
open Filter MeasureTheory
open scoped BigOperators Classical MatrixGroups
open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal CubicRamified
local notation "Eis" => ActualEisensteinCubic.O
namespace OAI.CubicEisenstein
theorem _root_.solution (u : Eisˣ) (j : ℕ) (hu : (u:Eis)=omega^j)
    (h : Eis) (hh : UnitCuspFrequency h u j)
    (v : ℝ) (hv : 0<v) (s : ℂ) (hs : 2<s.re) :
    (∫z in periodDomain,eisenstein (integralComplexMatrix (lowerCuspMatrix (u:Eis))*
      upperSection z v hv) s*ShortDraftTrace.breveE (-ninthCuspFrequency h*z))=
      ((v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v))*
        ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding (u:Eis))*
          unramifiedCubicGaussSeries s (3*h*(u:Eis)) := by
  have hhSum := hasSum_unitLowerIntegrals u v hv s (ninthCuspFrequency h) hs
  rw [←hhSum.tsum_eq,hhSum.summable.tsum_sigma]
  simp_rw [unitDenominator_integral_formula u j hu h hh _ v hv s hs]
  have he : (∑'a:PrimaryLower,
      ((v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v))*
        ((‖eisEmbedding a.val‖^2:ℝ):ℂ)^(-s)*unitLowerGauss h u a.val)=
      ((v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v))*unitCuspArithmeticSeries s h u := by
    rw [unitCuspArithmeticSeries,←tsum_mul_left]
    apply tsum_congr
    intro a
    ring
  rw [he,unitCuspArithmeticSeries_eq s h u j hu hh]
  ring
end OAI.CubicEisenstein
