-- Prove2me | solution 1 for OAI.TraceConeClassification.ExtendedTrace.smul_mem_finiteSquareSet
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:25:46.746716+00:00
-- url     : https://prove2.me/submissions/66a64451-8a3b-4101-b864-c2feb6a96e25

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_a5.hex_ba.Def_TraceIdealTransportSupport

set_option autoImplicit false

namespace OAI

noncomputable section
open Filter Topology
open scoped NNReal ENNReal

namespace TraceConeClassification

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace

variable (τ : ExtendedTrace A)

lemma map_scale_all (r : ℝ≥0) (a : Positive A) :
    τ (Positive.scale r a) = (r : ℝ≥0∞) * τ a := by
  rcases eq_or_lt_of_le r.2 with h | h
  · have hr : r = 0 := NNReal.eq (by simpa using h.symm)
    subst r
    simpa [Positive.scale, Positive.zero] using τ.map_zero
  · exact τ.map_scale r h a

lemma smul_mem_finiteSquareSet_oai (c : ℂ) {x : A} (hx : x ∈ τ.finiteSquareSet) :
    c • x ∈ τ.finiteSquareSet := by
  let r : ℝ≥0 := ⟨Complex.normSq c, Complex.normSq_nonneg c⟩
  have heq : Positive.starMul (c • x) = Positive.scale r (Positive.starMul x) := by
    apply Subtype.ext
    dsimp [Positive.starMul, Positive.scale, r]
    simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    change (c * star c) • (star x * x) = (Complex.normSq c : ℝ) • (star x * x)
    rw [mul_comm c (star c)]
    change ((starRingEnd ℂ) c * c) • (star x * x) = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.coe_smul]
  change τ (Positive.starMul (c • x)) < ∞
  rw [heq, τ.map_scale_all]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hx

end ExtendedTrace

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.ExtendedTrace.smul_mem_finiteSquareSet_oai := @OAI.TraceConeClassification.ExtendedTrace.smul_mem_finiteSquareSet_oai
