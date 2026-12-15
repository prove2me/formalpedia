-- Prove2me | solution 1 for WassermanFaust.IsBernoulli.prob_dyad
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:09:35.542197+00:00
-- url     : https://prove2.me/submissions/df036a14-6018-4bea-a4cf-e81cce865495

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

section
open Finset MeasureTheory ProbabilityTheory HollandLeinhardt

namespace WassermanFaust

section Homogeneous

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

end Homogeneous

variable {g : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

lemma IsBernoulli.prob_eq (hX : IsBernoulli μ X p) {i j : Fin g} (hij : i ≠ j) (s : Bool) :
    μ.real {ω | X ω i j = s} = if s then p else 1 - p := by
  cases s
  · have : {ω | X ω i j = false} = {ω | X ω i j = true}ᶜ := by ext; simp
    have hm : MeasurableSet {ω | X ω i j = true} := (hX.measurable i j) (measurableSet_singleton true)
    rw [this, probReal_compl_eq_one_sub hm, hX.prob i j hij]
    rfl
  · exact hX.prob i j hij

end WassermanFaust
end

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}
theorem solution (hX : IsBernoulli μ X p) {a b : Fin g} (hab : a ≠ b)
    (u : IsoClass 2) :
    μ.real {ω | dyadOf (X ω a b) (X ω b a) = u} = dyadProb p u := by
  let Z : Ω → Bool × Bool := fun ω => (X ω a b, X ω b a)
  have hZ : Measurable Z := (hX.measurable a b).prodMk (hX.measurable b a)
  let T : Finset (Bool × Bool) := {x | dyadOf x.1 x.2 = u}
  have hset : {ω | dyadOf (X ω a b) (X ω b a) = u} = Z ⁻¹' ↑T := by ext ω; simp [Z, T]
  rw [hset, ← sum_measureReal_preimage_singleton T fun y _ => hZ (measurableSet_singleton y),
    dyadProb]
  refine sum_congr rfl fun x _ => ?_
  have hind : IndepFun (arcs X ⟨(a, b), hab⟩) (arcs X ⟨(b, a), hab.symm⟩) μ :=
    hX.indep.indepFun (by simp [hab])
  have hpre : Z ⁻¹' {x} = (arcs X ⟨(a, b), hab⟩) ⁻¹' {x.1} ∩ (arcs X ⟨(b, a), hab.symm⟩) ⁻¹' {x.2} := by
    ext ω; simp [Z, arcs, Prod.ext_iff]
  rw [hpre, measureReal_def, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
    (measurableSet_singleton _), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rw [← hX.prob_eq hab, ← hX.prob_eq hab.symm]
  rfl
