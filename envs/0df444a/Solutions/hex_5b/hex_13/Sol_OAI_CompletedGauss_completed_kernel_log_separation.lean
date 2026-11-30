-- Prove2me | solution 1 for OAI.CompletedGauss.completed_kernel_log_separation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-09T11:22:33.017137+00:00
-- url     : https://prove2.me/submissions/3f53a495-3025-45f4-8fc9-3bc39547ada1

import Definitions.hex_21.hex_04.Def_OAI_NumberTheory_DirichletL_CubicSieve_NormalizedMass
import Definitions.hex_dc.hex_ff.Def_OAI_NumberTheory_DirichletL_GaussSum_ReflectedBranches
import Theorems.hex_1b.hex_cd.Thm_OAI_CubicReflectionKernel_paperKernel_compact_source_smooth
import Theorems.hex_86.hex_ed.Thm_OAI_CubicReflectionKernel_paperKernel_euler_source_uniform_weighted_bound
import Theorems.hex_de.hex_35.Thm_OAI_LocalLogFourier_coupled_positive_log_separation_envelope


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
open scoped BigOperators Classical
open OAI.CompletedGauss
open scoped BigOperators Classical SchwartzMap ContDiff Topology
open MeasureTheory Filter
namespace OAI.CompletedGauss
theorem _root_.solution
    {ι : Type*} [Fintype ι] (V : ι→ℝ→ℂ) (slope M : ι→ℝ)
    (hM : ∀i,0≤M i) (hV : ∀i y,V i y≠0 → |y|≤M i)
    (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a)
    (hsupp : Function.support W⊆Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (A J : ℕ) :
    ∃C : ℝ,0≤C ∧ ∀R : ℝ,0<R → ∃B : 𝓢(ℝ,ℂ),
      (∀y : ι→ℝ,(∏i,V i (y i))*CubicReflectionKernel.paperKernel (Vstar W)
          (R*Real.exp (∑i,slope i*y i))=
        ∫t : ℝ,(∏i,V i (y i)*FourierBridge.logPhase t (slope i*y i))*B t) ∧
      Integrable (fun t : ℝ => (1+‖t‖)^J*‖B t‖) volume ∧
      (1+R)^A*(∫t : ℝ,(1+‖t‖)^J*‖B t‖)≤C ∧
      (∀t : ℝ,(1+R)^A*(1+‖t‖)^J*‖B t‖≤C) := by
  let S := vstarSchwartz W a b ha hsupp hW
  obtain ⟨s,D,hD,hbound⟩ := CubicReflectionKernel.paperKernel_euler_source_uniform_weighted_bound
    a b ha A (J+(volume : Measure ℝ).integrablePower)
  have hF := CubicReflectionKernel.paperKernel_compact_source_smooth (Vstar W) a b ha
    (Vstar_support W a b hsupp) (Vstar_contDiff W a b ha hsupp hW)
  apply LocalLogFourier.coupled_positive_log_separation_envelope V (CubicReflectionKernel.paperKernel (Vstar W))
    slope M hM hV hF A J (D*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) S) (by positivity)
  intro i hi x hx
  have he : (S : ℝ→ℂ)=Vstar W := rfl
  have hb := hbound S (Vstar_support W a b hsupp) i hi x hx
  rw [he] at hb
  exact hb
end OAI.CompletedGauss
