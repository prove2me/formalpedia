-- Prove2me | solution 1 for GlobalTheory.AdelicSplit.rightInv_of_prod
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T06:05:40.701188+00:00
-- url     : https://prove2.me/submissions/f3aa71ac-1eb8-4145-a94d-e5d01b41fce1

import Mathlib

open MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
noncomputable section
open scoped NNReal ENNReal
variable {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
  [IsTopologicalGroup A] [IsTopologicalGroup B] [LocallyCompactSpace A] [LocallyCompactSpace B]
  [SecondCountableTopology A] [SecondCountableTopology B] [T2Space A] [T2Space B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]

theorem solution (h : ∀ μ : Measure (A × B), μ.IsHaarMeasure → μ.IsMulRightInvariant)
    (ν : Measure B) (hν : ν.IsHaarMeasure) : ν.IsMulRightInvariant := by
  let K₀ : TopologicalSpace.PositiveCompacts A := Classical.arbitrary _
  let μA := Measure.haarMeasure K₀
  have hμ := h (μA.prod ν) inferInstance
  constructor
  intro b
  have h1 : (μA.prod ν).map (· * ((1 : A), b)) = μA.prod ν := hμ.map_mul_right_eq_self _
  have h2 : (μA.prod ν).map (· * ((1 : A), b)) = μA.prod (ν.map (· * b)) := by
    have := Measure.map_prod_map μA ν (f := fun a : A => a * 1) (g := fun x : B => x * b)
      (by fun_prop) (by fun_prop)
    simp only [mul_one, Measure.map_id'] at this
    rw [this]; congr 1; funext x; ext <;> simp
  ext E hE
  have := congrArg (fun m => m ((K₀ : Set A) ×ˢ E)) (h2.symm.trans h1)
  simp only [Measure.prod_prod, μA, Measure.haarMeasure_self, one_mul] at this
  exact this
