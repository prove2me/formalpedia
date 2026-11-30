-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.card_specialUnitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:02:02.52399+00:00
-- url     : https://prove2.me/submissions/b0e9b927-dc21-4714-88ab-56ad39e17117

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_bc.hex_33.Thm_GlobalTheory_FiniteOrders_two_le_of_card_eq_sq
import Theorems.hex_d1.hex_1f.Thm_GlobalTheory_FiniteOrders_card_unitaryGroup_int
import Theorems.hex_83.hex_31.Thm_GlobalTheory_FiniteOrders_card_specialUnitaryGroup_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Module
namespace GlobalTheory.FiniteOrders
section Field
variable {K : Type*} [Field K] [StarRing K]
end Field
section Sphere
variable {K : Type*} [Field K] [StarRing K]
end Sphere
section Frames
variable {K : Type*} [Field K] [StarRing K]
section
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
end
universe u
end Frames
section Groups
variable {K : Type*} [Field K] [StarRing K]
private theorem prod_eq (q ε : ℚ) (hq : q ≠ 0) (n : ℕ) :
    ∏ i ∈ Finset.range (n + 1), q ^ i * (q ^ (i + 1) - ε ^ (i + 1)) =
      (q ^ ((n + 1) ^ 2 - 1) * ∏ i ∈ Finset.Icc 2 (n + 1), (1 - ε ^ i * (q ^ i)⁻¹)) * (q - ε) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1 + 1)]
    have : (n + 1 + 1) ^ 2 - 1 = ((n + 1) ^ 2 - 1) + (n + 1) + (n + 1 + 1) := by
      have h1 : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + (n + 1) + (n + 1 + 1) := by ring
      have h2 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    rw [this, pow_add q (_ + (n + 1)) (n + 1 + 1), pow_add q (_ - 1) (n + 1)]
    field_simp
section Abstract
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
end Abstract
end Groups
section Linear
variable {F : Type*} [Field F] [Finite F]
end Linear
section Frobenius
end Frobenius
end GlobalTheory.FiniteOrders
end

set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
namespace GlobalTheory.FiniteOrders
theorem _root_.solution [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (ι : Type*) [Fintype ι] [DecidableEq ι] {r : ℕ}
    (hr : Fintype.card ι = r) (h0 : 1 ≤ r) :
    (Nat.card (Matrix.specialUnitaryGroup ι K) : ℚ) =
      (q : ℚ) ^ (r ^ 2 - 1) * ∏ i ∈ Finset.Icc 2 r, (1 - (-1) ^ i * ((q : ℚ) ^ i)⁻¹) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hq2 := two_le_of_card_eq_sq hq
  have h1 := card_unitaryGroup_int hq hs ι
  rw [← card_specialUnitaryGroup_mul hq hs ι, hr] at h1
  have h2 := congrArg (Int.cast : ℤ → ℚ) h1
  push_cast at h2
  rw [prod_eq _ _ (by positivity), sub_neg_eq_add] at h2
  exact mul_right_cancel₀ (by positivity) h2
end GlobalTheory.FiniteOrders
