-- Prove2me | solution 1 for lawsOfFiniteRandomMeasuresDeterminedByGeneratingPiCountsV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:51:47.881229+00:00
-- url     : https://prove2.me/submissions/d8e2e85a-fab5-4cf1-a4df-df67cc935f1a

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Projective
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} [mE : MeasurableSpace E] (S : Set (Set E))
    (hgen : mE = MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    (hu : Set.univ ∈ S)
    (P Q : Measure (Measure E)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : ∀ᵐ μ ∂P, μ Set.univ ≠ ⊤) (hQ : ∀ᵐ μ ∂Q, μ Set.univ ≠ ⊤)
    (hLaw : ∀ I : Finset S,
      Measure.map (fun (μ : Measure E) (i : I) => μ i.val.val) P =
      Measure.map (fun (μ : Measure E) (i : I) => μ i.val.val) Q) : P = Q := by
  classical
  let C (μ : Measure E) (i : S) := μ i.val
  have hs (i : S) : MeasurableSet i.val := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom i.property
  have hC : Measurable C := measurable_pi_lambda _ (fun i => Measure.measurable_coe (hs i))
  let R (I : Finset S) := Measure.map (fun (μ : Measure E) (i : I) => μ i.val.val) P
  have hCR (M : Measure (Measure E)) (I : Finset S) :
      (Measure.map C M).map I.restrict = Measure.map (fun (μ : Measure E) (i : I) => μ i.val.val) M := by
    rw [Measure.map_map (Finset.measurable_restrict I) hC]
    rfl
  have hEq : Measure.map C P = Measure.map C Q :=
    IsProjectiveLimit.unique (P := R) (fun I => hCR P I) (fun I => (hCR Q I).trans (hLaw I).symm)
  let Z (μ : Measure E) : Measure E := if μ Set.univ = ⊤ then 0 else μ
  have hZ : @Measurable _ _ (MeasurableSpace.comap C MeasurableSpace.pi) (@Measure.instMeasurableSpace E mE) Z := by
    letI : MeasurableSpace (Measure E) := MeasurableSpace.comap C MeasurableSpace.pi
    have hcoord (i : S) : Measurable (fun μ : Measure E => μ i.val) :=
      (measurable_pi_apply i).comp (Measurable.of_comap_le le_rfl : Measurable C)
    have hU : MeasurableSet {μ : Measure E | μ Set.univ = ⊤} :=
      measurableSet_eq_fun (hcoord ⟨Set.univ,hu⟩) measurable_const
    letI (μ : Measure E) : IsFiniteMeasure (Z μ) := by
      dsimp [Z]
      split_ifs with hh
      · infer_instance
      · exact ⟨lt_top_iff_ne_top.mpr hh⟩
    have heval (s : S) : Measurable (fun μ => Z μ s.val) := by
      have hh : (fun μ => Z μ s.val) = (fun μ : Measure E => if μ Set.univ = ⊤ then 0 else μ s.val) := by
        funext μ
        by_cases h : μ Set.univ = ⊤ <;> simp [Z,h]
      rw [hh]
      exact Measurable.ite hU measurable_const (hcoord s)
    exact Measurable.measure_of_isPiSystem hgen hpi (fun s h => heval ⟨s,h⟩) (heval ⟨Set.univ,hu⟩)
  apply Measure.ext
  intro T hT
  have hT' := hZ hT
  obtain ⟨V,hV,hpre⟩ := hT'
  have hA (M : Measure (Measure E)) (hm : ∀ᵐ μ ∂M, μ Set.univ ≠ ⊤) : M T = (Measure.map C M) V := by
    rw [Measure.map_apply hC hV,hpre]
    apply measure_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [hm] with μ hμ
    simp only [Set.mem_preimage,Z,if_neg hμ]
  exact (hA P hP).trans ((congrArg (fun M : Measure (S → ENNReal) => M V) hEq).trans (hA Q hQ).symm)

