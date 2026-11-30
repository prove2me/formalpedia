-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.sphereCard_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:21.779063+00:00
-- url     : https://prove2.me/submissions/60d9c04a-fbbf-4a87-bbe6-a1bdc0e1faac

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
namespace GlobalTheory.FiniteOrders
theorem _root_.solution [Fintype K] (n : ℕ) (c : K) :
    sphereCard K (n + 1) c = ∑ t : K, sphereCard K n (c - t * star t) := by
  unfold sphereCard
  rw [← Nat.card_sigma]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun p : (Σ t : K, {x : Fin n → K // ∑ i, x i * star (x i) = c - t * star t}) =>
      (⟨Fin.cons p.1 p.2.1, by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [p.2.2]; ring⟩ :
        {x : Fin (n + 1) → K // ∑ i, x i * star (x i) = c})) ⟨?_, ?_⟩)
  · rintro ⟨t, x, hx⟩ ⟨t', x', hx'⟩ h
    have h' : (Fin.cons t x : Fin (n + 1) → K) = Fin.cons t' x' := congrArg Subtype.val h
    obtain ⟨rfl, rfl⟩ := Fin.cons_injective2.eq_iff.1 h'
    rfl
  · rintro ⟨x, hx⟩
    refine ⟨⟨x 0, Fin.tail x, ?_⟩, Subtype.ext (Fin.cons_self_tail x)⟩
    rw [Fin.sum_univ_succ] at hx
    rw [← hx]; simp [Fin.tail]
end GlobalTheory.FiniteOrders
