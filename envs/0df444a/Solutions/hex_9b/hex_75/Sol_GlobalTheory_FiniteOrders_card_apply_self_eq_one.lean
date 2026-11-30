-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.card_apply_self_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:42:11.608931+00:00
-- url     : https://prove2.me/submissions/42db2dc0-8b59-400b-888a-c86a0b413603

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_8a.hex_1e.Thm_GlobalTheory_FiniteOrders_sphereCard_succ_one
import Theorems.hex_32.hex_20.Thm_GlobalTheory_FiniteOrders_IsOrthonormal_apply_eq_sum
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_FiniteOrders_exists_orthonormal_basis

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
universe u
namespace GlobalTheory.FiniteOrders
theorem _root_.solution [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : ∀ x y, h y x = star (h x y))
    (hnd : ∀ x, (∀ y, h x y = 0) → x = 0) {n : ℕ} (hn : finrank K V = n + 1) :
    (Nat.card {v : V // h v v = 1} : ℤ) = q ^ n * (q ^ (n + 1) - (-1) ^ (n + 1)) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis hs hh hnd (ι := Fin (n + 1)) (by simp [hn])
  rw [← sphereCard_succ_one hq hs, sphereCard]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquiv b.equivFun.toEquiv fun x => ?_)
  rw [hb.apply_eq_sum]
  rfl
end GlobalTheory.FiniteOrders
