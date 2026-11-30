-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.defectivePathStateLaws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:38.216348+00:00
-- url     : https://prove2.me/submissions/776ebdf5-4f8d-4906-8876-1dd7f07b4028

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_c4.hex_a6.Thm_Kyprianou_Ch04_convolutionPowerPreservesProbability
import Theorems.hex_f5.hex_2b.Thm_Kyprianou_Ch05_WorkerG_restrictedMapOfPreimage
import Theorems.hex_27.hex_bf.Thm_Kyprianou_Ch05_WorkerG_defectiveFreshPathTransition
import Theorems.hex_e0.hex_f2.Thm_Kyprianou_Ch05_WorkerG_defectiveFreshPathMark

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open Kyprianou.Ch05

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (F : Measure ℝ) [IsProbabilityMeasure F] (r : ENNReal) (hr : r < 1)
    (C : Set E) (hC : MeasurableSet C) (j : E → ℝ) (R : E → E)
    (hj : Measurable j) (hR : Measurable R)
    (hFresh : (μ.restrict C).map (fun z => (j z,R z)) = (r • F).prod μ)
    (S : ℕ → Ω → ℝ) (Z : ℕ → Ω → E) (D : ℕ → Set Ω)
    (hmS : ∀ n, Measurable (S n)) (hmZ : ∀ n, Measurable (Z n))
    (hS0 : S 0 = fun _ => 0) (hZ0 : P.map (Z 0) = μ) (hD0 : D 0 = univ)
    (hS : ∀ n, S (n+1) = fun w => S n w + j (Z n w))
    (hZ : ∀ n, Z (n+1) = R ∘ Z n)
    (hD : ∀ n, D (n+1) = D n ∩ (Z n) ⁻¹' C) :
    (∀ n, (P.restrict (D n)).map (fun w => (S n w,Z n w)) =
      (r^n • renewalConvolutionPower F n).prod μ) ∧
    (∀ n, (P.restrict (D (n+1))).map (fun w => (S n w,j (Z n w))) =
      (r^(n+1) • renewalConvolutionPower F n).prod F) := by
  have hMark : (μ.restrict C).map j = r • F := by
    have h := congrArg (fun ν : Measure (ℝ × E) => ν.map Prod.fst) hFresh
    rw [Measure.map_map measurable_fst (hj.prodMk hR), Measure.map_fst_prod,
      measure_univ, one_smul] at h
    exact h
  have hRestr (n : ℕ) :
      (P.restrict (D (n+1))).map (fun w => (S n w,Z n w)) =
      ((P.restrict (D n)).map (fun w => (S n w,Z n w))).restrict (univ ×ˢ C) := by
    rw [hD]
    have hp : (fun w => (S n w,Z n w)) ⁻¹' (univ ×ˢ C) = (Z n) ⁻¹' C := by ext w; simp
    rw [← hp]
    exact Kyprianou.Ch05.WorkerG.restrictedMapOfPreimage P (D n) (fun w => (S n w,Z n w))
      ((hmS n).prodMk (hmZ n)) (univ ×ˢ C) (MeasurableSet.univ.prod hC)
  have hState (n : ℕ) : (P.restrict (D n)).map (fun w => (S n w,Z n w)) =
      (r^n • renewalConvolutionPower F n).prod μ := by
    induction n with
    | zero =>
      rw [hD0,Measure.restrict_univ,hS0,pow_zero,one_smul]
      change P.map (fun w => (0,Z 0 w)) = (Measure.dirac 0).prod μ
      rw [Measure.dirac_prod,← hZ0,Measure.map_map measurable_prodMk_left (hmZ 0)]
      rfl
    | succ n ih =>
      let η : Measure ℝ := r^n • renewalConvolutionPower F n
      let : IsProbabilityMeasure (renewalConvolutionPower F n) :=
        Kyprianou.Ch04.convolutionPowerPreservesProbability F n
      let : SFinite η := by dsimp [η]; infer_instance
      rw [hS,hZ]
      have hmap : Measurable (fun p : ℝ × E => (p.1+j p.2,R p.2)) :=
        (measurable_fst.add (hj.comp measurable_snd)).prodMk (hR.comp measurable_snd)
      change (P.restrict (D (n+1))).map
        ((fun p : ℝ × E => (p.1+j p.2,R p.2)) ∘ fun w => (S n w,Z n w)) = _
      rw [← Measure.map_map hmap ((hmS n).prodMk (hmZ n)),hRestr n,ih]
      change ((η.prod μ).restrict (univ ×ˢ C)).map _ = _
      rw [Kyprianou.Ch05.WorkerG.defectiveFreshPathTransition μ η F r (ne_of_lt (hr.trans ENNReal.one_lt_top))
        C j R hj hR hFresh, Measure.conv_smul_right]
      dsimp [η]
      rw [Measure.conv_smul_left,smul_smul,← pow_succ']
      rfl
  refine ⟨hState,?_⟩
  intro n
  let η : Measure ℝ := r^n • renewalConvolutionPower F n
  let : IsProbabilityMeasure (renewalConvolutionPower F n) :=
    Kyprianou.Ch04.convolutionPowerPreservesProbability F n
  let : SFinite η := by dsimp [η]; infer_instance
  change (P.restrict (D (n+1))).map
    ((fun p : ℝ × E => (p.1,j p.2)) ∘ fun w => (S n w,Z n w)) = _
  have hm : Measurable (fun p : ℝ × E => (p.1,j p.2)) := measurable_fst.prodMk (hj.comp measurable_snd)
  rw [← Measure.map_map hm
    ((hmS n).prodMk (hmZ n)),hRestr n,hState n]
  change ((η.prod μ).restrict (univ ×ˢ C)).map _ = _
  rw [Kyprianou.Ch05.WorkerG.defectiveFreshPathMark μ η F r C j hj hMark]
  dsimp [η]
  rw [smul_smul,← pow_succ']
