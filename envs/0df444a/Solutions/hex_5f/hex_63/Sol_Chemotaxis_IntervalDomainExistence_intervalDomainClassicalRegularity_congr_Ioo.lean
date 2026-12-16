-- Prove2me | solution 1 for Chemotaxis.IntervalDomainExistence.intervalDomainClassicalRegularity_congr_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:54.356319+00:00
-- url     : https://prove2.me/submissions/8e5924ce-0de9-46b4-b6f6-96985f2afc0b

import Definitions.hex_51.hex_01.Def_Chemotaxis_PDE_Interval_IntervalDomainExistence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.IntervalDomainExistence

theorem solution
    {T : ℝ} {u v U V : ℝ → intervalDomainPoint → ℝ}
    (hreg : intervalDomainClassicalRegularity T U V)
    (hEq : ∀ t, 0 < t → t < T → u t = U t)
    (hEqV : ∀ t, 0 < t → t < T → v t = V t) :
    intervalDomainClassicalRegularity T u v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- First conjunct: lifts of `u t, v t` equal lifts of `U t, V t` (pointwise
    -- function equality lifts to equal extensions), so C² transfers verbatim.
    intro t ht
    have huL : intervalDomainLift (u t) = intervalDomainLift (U t) := by
      rw [hEq t ht.1 ht.2]
    have hvL : intervalDomainLift (v t) = intervalDomainLift (V t) := by
      rw [hEqV t ht.1 ht.2]
    rw [huL, hvL]
    exact hreg.1 t ht
  · -- Second conjunct: the time slices `s ↦ u s x` and `s ↦ U s x` agree on the
    -- open `(0,T)`, hence are `EventuallyEq` near each interior `t`, so
    -- differentiability transfers.
    intro x t ht
    have huEv : (fun s : ℝ => u s x) =ᶠ[nhds t] (fun s : ℝ => U s x) :=
      Set.EqOn.eventuallyEq_of_mem
        (fun s hs => by rw [hEq s hs.1 hs.2])
        (isOpen_Ioo.mem_nhds ht)
    have hvEv : (fun s : ℝ => v s x) =ᶠ[nhds t] (fun s : ℝ => V s x) :=
      Set.EqOn.eventuallyEq_of_mem
        (fun s hs => by rw [hEqV s hs.1 hs.2])
        (isOpen_Ioo.mem_nhds ht)
    obtain ⟨⟨hU, hV⟩, hcontU, hcontV⟩ := hreg.2.1 x t ht
    -- For the continuity of `∂ₜ`: on the open `(0,T)` the slices agree, and
    -- `deriv` at an interior point depends only on a neighbourhood, so the two
    -- time-derivative fields agree pointwise on `(0,T)`.
    have hderivEqU : Set.EqOn (fun s : ℝ => deriv (fun r : ℝ => u r x) s)
        (fun s : ℝ => deriv (fun r : ℝ => U r x) s) (Set.Ioo (0 : ℝ) T) := by
      intro s hs
      have hEv : (fun r : ℝ => u r x) =ᶠ[nhds s] (fun r : ℝ => U r x) :=
        Set.EqOn.eventuallyEq_of_mem
          (fun r hr => by rw [hEq r hr.1 hr.2]) (isOpen_Ioo.mem_nhds hs)
      simp only [hEv.deriv_eq]
    have hderivEqV : Set.EqOn (fun s : ℝ => deriv (fun r : ℝ => v r x) s)
        (fun s : ℝ => deriv (fun r : ℝ => V r x) s) (Set.Ioo (0 : ℝ) T) := by
      intro s hs
      have hEv : (fun r : ℝ => v r x) =ᶠ[nhds s] (fun r : ℝ => V r x) :=
        Set.EqOn.eventuallyEq_of_mem
          (fun r hr => by rw [hEqV r hr.1 hr.2]) (isOpen_Ioo.mem_nhds hs)
      simp only [hEv.deriv_eq]
    exact ⟨⟨(huEv.differentiableAt_iff).mpr hU,
        (hvEv.differentiableAt_iff).mpr hV⟩,
      hcontU.congr hderivEqU, hcontV.congr hderivEqV⟩
  · -- Fifth conjunct: JOINT time-derivative continuity transfers.  On the open
    -- `(0,T)` the lifts `lift(u s) = lift(U s)` (pointwise `u s = U s` lifts to
    -- equal extensions), so near each interior `t` the time slices agree and the
    -- joint derivative fields agree on the slab; `ContinuousOn.congr` transfers
    -- `hreg`'s joint continuity.
    obtain ⟨hjU, hjV⟩ := hreg.2.2.1
    have hliftEq : ∀ s, 0 < s → s < T →
        intervalDomainLift (u s) = intervalDomainLift (U s) := by
      intro s hs0 hsT; rw [hEq s hs0 hsT]
    have hliftEqV : ∀ s, 0 < s → s < T →
        intervalDomainLift (v s) = intervalDomainLift (V s) := by
      intro s hs0 hsT; rw [hEqV s hs0 hsT]
    refine ⟨ContinuousOn.congr hjU ?_, ContinuousOn.congr hjV ?_⟩
    · rintro ⟨t, x⟩ ⟨ht, _hx⟩
      simp only [Function.uncurry]
      have hEv : (fun s : ℝ => intervalDomainLift (u s) x) =ᶠ[nhds t]
          (fun s : ℝ => intervalDomainLift (U s) x) :=
        Set.EqOn.eventuallyEq_of_mem
          (fun s hs => by rw [hliftEq s hs.1 hs.2]) (isOpen_Ioo.mem_nhds ht)
      rw [hEv.deriv_eq]
    · rintro ⟨t, x⟩ ⟨ht, _hx⟩
      simp only [Function.uncurry]
      have hEv : (fun s : ℝ => intervalDomainLift (v s) x) =ᶠ[nhds t]
          (fun s : ℝ => intervalDomainLift (V s) x) :=
        Set.EqOn.eventuallyEq_of_mem
          (fun s hs => by rw [hliftEqV s hs.1 hs.2]) (isOpen_Ioo.mem_nhds ht)
      rw [hEv.deriv_eq]
  · -- Sixth conjunct: lifts of `u t, v t` equal lifts of `U t, V t`, so the
    -- one-sided endpoint derivative limits transfer verbatim.
    intro t ht
    have huL : intervalDomainLift (u t) = intervalDomainLift (U t) := by
      rw [hEq t ht.1 ht.2]
    have hvL : intervalDomainLift (v t) = intervalDomainLift (V t) := by
      rw [hEqV t ht.1 ht.2]
    rw [huL, hvL]
    exact hreg.2.2.2.1 t ht
  · -- Fifth conjunct: lifts of `u t, v t` equal lifts of `U t, V t`, so the
    -- closed-`Icc` `C²` + endpoint Neumann transfer verbatim.
    intro t ht
    have huL : intervalDomainLift (u t) = intervalDomainLift (U t) := by
      rw [hEq t ht.1 ht.2]
    have hvL : intervalDomainLift (v t) = intervalDomainLift (V t) := by
      rw [hEqV t ht.1 ht.2]
    rw [huL, hvL]
    exact hreg.2.2.2.2.1 t ht
  · -- Sixth conjunct: closed-slab joint `∂ₜ` continuity transfers via congr.
    obtain ⟨hjU, hjV⟩ := hreg.2.2.2.2.2.1
    have hliftEq : ∀ s, 0 < s → s < T →
        intervalDomainLift (u s) = intervalDomainLift (U s) := by
      intro s hs0 hsT; rw [hEq s hs0 hsT]
    have hliftEqV : ∀ s, 0 < s → s < T →
        intervalDomainLift (v s) = intervalDomainLift (V s) := by
      intro s hs0 hsT; rw [hEqV s hs0 hsT]
    refine ⟨ContinuousOn.congr hjU ?_, ContinuousOn.congr hjV ?_⟩
    · rintro ⟨t, x⟩ ⟨ht, _hx⟩
      simp only [Function.uncurry]
      have hEv : (fun s : ℝ => intervalDomainLift (u s) x) =ᶠ[nhds t]
          (fun s : ℝ => intervalDomainLift (U s) x) :=
        Set.EqOn.eventuallyEq_of_mem
          (fun s hs => by rw [hliftEq s hs.1 hs.2]) (isOpen_Ioo.mem_nhds ht)
      rw [hEv.deriv_eq]
    · rintro ⟨t, x⟩ ⟨ht, _hx⟩
      simp only [Function.uncurry]
      have hEv : (fun s : ℝ => intervalDomainLift (v s) x) =ᶠ[nhds t]
          (fun s : ℝ => intervalDomainLift (V s) x) :=
        Set.EqOn.eventuallyEq_of_mem
          (fun s hs => by rw [hliftEqV s hs.1 hs.2]) (isOpen_Ioo.mem_nhds ht)
      rw [hEv.deriv_eq]
  · -- Ninth conjunct (R1): closed-slab joint SOLUTION-field continuity transfers
    -- via congr.  On the slab `Ioo 0 T ×ˢ Icc 0 1` the field
    -- `(t,x) ↦ lift (u t) x` equals `(t,x) ↦ lift (U t) x` pointwise (since
    -- `u t = U t` for `t ∈ (0,T)`), so `ContinuousOn.congr` transfers `hreg`'s
    -- joint solution-field continuity.
    obtain ⟨hjU, hjV⟩ := hreg.2.2.2.2.2.2
    refine ⟨ContinuousOn.congr hjU ?_, ContinuousOn.congr hjV ?_⟩
    · rintro ⟨t, x⟩ ⟨ht, _hx⟩
      simp only [Function.uncurry]
      rw [hEq t ht.1 ht.2]
    · rintro ⟨t, x⟩ ⟨ht, _hx⟩
      simp only [Function.uncurry]
      rw [hEqV t ht.1 ht.2]
