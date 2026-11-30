-- Prove2me | solution 1 for GlobalTheory.UnipAvg.tsum_eq_tsum_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:53:46.741169+00:00
-- url     : https://prove2.me/submissions/2eb9e8e1-d693-4a2a-a9b0-12da39797da7

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open GlobalTheory GlobalTheory.UnipAvg
namespace GlobalTheory.UnipAvg
theorem _root_.solution {A : Type*} [Group A] (S : Subgroup A) (f : A → ℝ≥0∞) :
    ∑' a, f a = ∑' q : A ⧸ S, ∑' s : S, f (q.out * s) := by
  have key : ∀ (q : A ⧸ S) (s : S), (QuotientGroup.mk (q.out * s) : A ⧸ S) = q := fun q s => by
    rw [QuotientGroup.mk_mul_of_mem _ s.2, QuotientGroup.out_eq']
  let e : (A ⧸ S) × S → A := fun p => p.1.out * p.2
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨q, s⟩ ⟨q', s'⟩ h
      simp only [e] at h
      have hq : q = q' := by rw [← key q s, ← key q' s', h]
      subst hq
      simp only [Prod.mk.injEq, true_and]
      exact Subtype.ext (mul_left_cancel h)
    · intro a
      refine ⟨(QuotientGroup.mk a, ⟨(QuotientGroup.mk a : A ⧸ S).out⁻¹ * a, ?_⟩), ?_⟩
      · exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
      · simp [e]
  rw [← (Equiv.ofBijective e he).tsum_eq]
  exact ENNReal.tsum_prod (f := fun (q : A ⧸ S) (s : S) => f (q.out * s))
end GlobalTheory.UnipAvg
