-- Prove2me | solution 1 for WassermanFaust.subgraphClass_pair
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:48.692217+00:00
-- url     : https://prove2.me/submissions/74799bd9-5ee7-4252-9bec-da07a11098a2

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

lemma dyadOf_comm (x y : Bool) : dyadOf x y = dyadOf y x := by
  cases x <;> cases y <;> rfl

lemma mk_eq_dyadOf : ∀ A : Digraph 2, (⟦A⟧ : IsoClass 2) = dyadOf (A 0 1) (A 1 0) := by
  decide

variable {g : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

end WassermanFaust
end

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
theorem solution {Ω : Type*} (X : Ω → Fin g → Fin g → Bool) (ω : Ω) {a b : Fin g}
    (hab : a ≠ b) : subgraphClass 2 X ω {a, b} = dyadOf (X ω a b) (X ω b a) := by
  have hK : #({a, b} : Finset (Fin g)) = 2 := card_pair hab
  have h0 := orderEmbOfFin_mem ({a, b} : Finset (Fin g)) hK 0
  have h1 := orderEmbOfFin_mem ({a, b} : Finset (Fin g)) hK 1
  rw [mem_insert, mem_singleton] at h0 h1
  unfold subgraphClass induced
  rw [dif_pos hK, mk_eq_dyadOf]
  set e := ({a, b} : Finset (Fin g)).orderEmbOfFin hK
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    simp only [h0, h1] at hne ⊢
  · exact absurd rfl hne
  · exact dyadOf_comm _ _
  · exact absurd rfl hne
