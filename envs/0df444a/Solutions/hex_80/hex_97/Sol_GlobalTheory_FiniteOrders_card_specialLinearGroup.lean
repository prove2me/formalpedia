-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.card_specialLinearGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:53:41.52986+00:00
-- url     : https://prove2.me/submissions/6e843c78-ab59-4d24-ac3f-2a5a9bd041dc

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_83.hex_5e.Thm_GlobalTheory_FiniteOrders_card_specialLinearGroup_mul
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
private theorem prod_GL (q : ℚ) (n : ℕ) :
    ∏ i ∈ Finset.range n, (q ^ n - q ^ i) =
      ∏ i ∈ Finset.range n, q ^ i * (q ^ (i + 1) - 1 ^ (i + 1)) := by
  rw [Finset.prod_mul_distrib, ← Finset.prod_range_reflect (fun i => q ^ (i + 1) - 1 ^ (i + 1)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [mul_sub, ← pow_add, one_pow, mul_one]
  congr 2
  omega
end Linear
section Frobenius
end Frobenius
end GlobalTheory.FiniteOrders
end

set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {F : Type*} [Field F] [Finite F]
namespace GlobalTheory.FiniteOrders
theorem _root_.solution {q : ℕ} (hq : Nat.card F = q)
    (ι : Type*) [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : Fintype.card ι = r) (h0 : 1 ≤ r) :
    (Nat.card (Matrix.SpecialLinearGroup ι F) : ℚ) =
      (q : ℚ) ^ (r ^ 2 - 1) * ∏ i ∈ Finset.Icc 2 r, (1 - ((q : ℚ) ^ i)⁻¹) := by
  have := Fintype.ofFinite F
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hq2 : 1 < q := hq ▸ Finite.one_lt_card
  have e : Nat.card (GL ι F) = Nat.card (GL (Fin r) F) :=
    Nat.card_congr (Units.mapEquiv
      (Matrix.reindexAlgEquiv F F (Fintype.equivFinOfCardEq hr)).toMulEquiv).toEquiv
  have h1 := card_specialLinearGroup_mul (F := F) ι
  rw [e, Matrix.card_GL_field, ← Nat.card_eq_fintype_card, hq,
    Fin.prod_univ_eq_prod_range (fun i => q ^ r - q ^ i)] at h1
  have h2 := congrArg (Nat.cast : ℕ → ℚ) h1
  rw [Nat.cast_mul, Nat.cast_sub hq2.le, Nat.cast_prod, Finset.prod_congr rfl fun i hi =>
    Nat.cast_sub (Nat.pow_le_pow_right (by omega) (Finset.mem_range.1 hi).le)] at h2
  push_cast at h2
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [prod_GL, prod_eq _ _ (by positivity)] at h2
  simp only [one_pow, one_mul] at h2
  refine mul_right_cancel₀ (sub_ne_zero.2 ?_) h2
  exact_mod_cast hq2.ne'
end GlobalTheory.FiniteOrders
