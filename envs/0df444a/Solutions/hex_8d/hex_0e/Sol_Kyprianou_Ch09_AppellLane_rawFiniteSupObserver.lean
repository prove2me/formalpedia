-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.rawFiniteSupObserver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:38:50.809295+00:00
-- url     : https://prove2.me/submissions/19b06a4f-9adc-45b7-93ca-4916eb00cde4

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Theorems.hex_97.hex_0a.Thm_Kyprianou_Ch08_StageB_rawPathInclusiveDepthObservable
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal

/-- A measurable raw-path observable for finite running upper suprema. -/
theorem solution :
    ∃ G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ, Measurable G ∧
      ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
        ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t) := by
  obtain ⟨H, hH, hHgeom⟩ := Kyprianou.Ch08.StageB.rawPathInclusiveDepthObservable
  let G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ := fun p =>
    H ((fun u => -p.1 u), ((p.2.untopD (0 : ℝ≥0) : ℝ≥0) : ℝ))
  have hm1 : Measurable (fun p : (ℝ≥0 → ℝ) × WithTop ℝ≥0 => fun u => -p.1 u) :=
    measurable_pi_lambda _ fun u => ((measurable_pi_apply u).comp measurable_fst).neg
  have hm2 : Measurable (fun p : (ℝ≥0 → ℝ) × WithTop ℝ≥0 =>
        ((p.2.untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_snd.untopD 0)
  refine ⟨G, hH.comp (hm1.prodMk hm2), ?_⟩
  intro f hf hrc hb t
  have hnegBound (r : ℝ≥0) : BddBelow {y : ℝ | ∃ u : ℝ≥0, u ≤ r ∧ y = -f u} := by
    obtain ⟨m, hm⟩ := hb r
    refine ⟨-m, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact neg_le_neg (hm ⟨u, hu, rfl⟩)
  change H ((fun u => -f u),(t : ℝ)) = sSup (f '' Iic t)
  rw [hHgeom (fun u : ℝ≥0 => -f u) (by simp [hf]) (fun u => (hrc u).neg) hnegBound,
    Real.toNNReal_coe]
  have hset : {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = -f u} = -(f '' Iic t) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      change -(-f u) ∈ f '' Iic t
      exact ⟨u, hu, by simp⟩
    · intro hy
      change -y ∈ f '' Iic t at hy
      obtain ⟨u, hu, he⟩ := hy
      exact ⟨u, hu, by rw [he, neg_neg]⟩
  rw [hset, Real.sInf_neg, neg_neg]
