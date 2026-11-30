-- Prove2me | solution 1 for GlobalTheory.Harm.det_isWeightedHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:31:07.103547+00:00
-- url     : https://prove2.me/submissions/418d50d3-8bb0-4d58-9e82-32e3e2636eb7

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ] {M : Type*} [AddCommMonoid M]
namespace GlobalTheory.Harm
theorem _root_.solution {σ ι : Type*} [Fintype ι] [DecidableEq ι] (w : σ → M)
    (A : Matrix ι ι (MvPolynomial σ R)) (u : ι → M)
    (h : ∀ a b, IsWeightedHomogeneous w (A a b) (u a)) :
    IsWeightedHomogeneous w A.det (∑ a, u a) := by
  rw [det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun s _ => ?_
  have h1 := IsWeightedHomogeneous.prod Finset.univ (fun i => A (s i) i) (fun i => u (s i))
    fun i _ => h _ _
  rw [Equiv.sum_comp s u] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with e | e
  · simpa [e] using h1
  · simpa [e] using h1.neg
end GlobalTheory.Harm
