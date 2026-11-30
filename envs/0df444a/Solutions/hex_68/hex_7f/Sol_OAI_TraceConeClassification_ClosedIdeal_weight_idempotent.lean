-- Prove2me | solution 1 for OAI.TraceConeClassification.ClosedIdeal.weight_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:47:53.965166+00:00
-- url     : https://prove2.me/submissions/799eabd2-3cbe-4669-b442-f0122785a78e

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Definitions.hex_cf.hex_93.Def_TraceIdealTransportClosedIdeal
import Theorems.hex_dc.hex_4f.Thm_OAI_TraceConeClassification_closed_ideal_weight_exists

set_option autoImplicit false

namespace OAI

noncomputable section
open Filter Topology Classical Unitization CStarAlgebra
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace

section
variable (τ : ExtendedTrace A)

@[ext] theorem ext {τ σ : ExtendedTrace A} (h : ∀ a, τ a = σ a) : τ = σ := by
  cases τ
  cases σ
  congr
  exact funext h

@[simp] theorem add_apply (τ σ : ExtendedTrace A) (a : Positive A) :
    τ.add σ a = τ a + σ a := rfl

end

end ExtendedTrace

namespace ClosedIdeal

lemma weight_apply (I : ClosedIdeal A) (a : Positive A) :
    I.weight a = if a.1 ∈ I.1 then 0 else ∞ :=
  (closed_ideal_weight_exists I.1 I.2.1 I.2.2.1 I.2.2.2).choose_spec a

@[simp] theorem weight_idempotent_oai (I : ClosedIdeal A) : I.weight.add I.weight = I.weight := by
  apply ExtendedTrace.ext
  intro a
  rw [ExtendedTrace.add_apply, weight_apply]
  split <;> simp

end ClosedIdeal

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.ClosedIdeal.weight_idempotent_oai := @OAI.TraceConeClassification.ClosedIdeal.weight_idempotent_oai
