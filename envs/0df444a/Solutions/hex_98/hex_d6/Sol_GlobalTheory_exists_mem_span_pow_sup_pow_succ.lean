-- Prove2me | solution 1 for GlobalTheory.exists_mem_span_pow_sup_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:45.920153+00:00
-- url     : https://prove2.me/submissions/f95bbc88-8726-46af-978c-abad8110fa0c

import Mathlib
import Definitions.hex_e6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBySetPowFreeOfCardPowNumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (F : Type) [Field F] [NumberField F] (w0 : Ideal (𝓞 F))
    (hmax : w0.IsMaximal) (hne : w0 ≠ ⊥) :
    ∃ π ∈ w0, ∀ j : ℕ, Ideal.span {π ^ j} ⊔ w0 ^ (j + 1) = w0 ^ j := by
  obtain ⟨π, hπ1, hπ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ w0 hne hmax.ne_top 1
  rw [pow_one] at hπ1
  have h1 : Ideal.span {π} ⊔ w0 ^ 2 = w0 := by
    have hle : Ideal.span {π} ⊔ w0 ^ 2 ≤ w0 :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 hπ1) (Ideal.pow_le_self two_ne_zero)
    obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2 hle
    have hK' : w0 ≤ K := by
      have h2 : w0 * w0 ≤ w0 * K := by rw [← hK, ← pow_two]; exact le_sup_right
      rw [← Ideal.dvd_iff_le] at h2 ⊢
      exact (mul_dvd_mul_iff_left hne).1 h2
    by_cases hKt : K = ⊤
    · rw [hK, hKt, Ideal.mul_top]
    · exfalso
      have hKe : w0 = K := hmax.eq_of_le hKt hK'
      apply hπ2
      have : π ∈ Ideal.span {π} ⊔ w0 ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self π)
      rw [hK, ← hKe, ← pow_two] at this
      simpa using this
  have hge : ∀ j : ℕ, w0 ^ j ≤ Ideal.span {π ^ j} ⊔ w0 ^ (j + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc w0 ^ (j + 1) = w0 ^ j * w0 := pow_succ _ _
        _ ≤ (Ideal.span {π ^ j} ⊔ w0 ^ (j + 1)) * (Ideal.span {π} ⊔ w0 ^ 2) :=
            Ideal.mul_mono ih h1.ge
        _ ≤ Ideal.span {π ^ (j + 1)} ⊔ w0 ^ (j + 1 + 1) := by
            rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
            refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
            · rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ]; exact le_sup_left
            · refine le_trans ?_ le_sup_right
              calc Ideal.span {π ^ j} * w0 ^ 2 ≤ w0 ^ j * w0 ^ 2 :=
                    Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_pow hπ1 j))
                _ = w0 ^ (j + 1 + 1) := by rw [← pow_add]
            · refine le_trans ?_ le_sup_right
              calc w0 ^ (j + 1) * Ideal.span {π} ≤ w0 ^ (j + 1) * w0 :=
                    Ideal.mul_mono_right ((Ideal.span_singleton_le_iff_mem _).2 hπ1)
                _ = w0 ^ (j + 1 + 1) := (pow_succ _ _).symm
            · refine le_trans ?_ le_sup_right
              calc w0 ^ (j + 1) * w0 ^ 2 = w0 * w0 ^ (j + 1 + 1) := by ring
                _ ≤ w0 ^ (j + 1 + 1) := Ideal.mul_le_right
  refine ⟨π, hπ1, fun j => le_antisymm (sup_le ?_ (Ideal.pow_le_pow_right (Nat.le_succ j))) (hge j)⟩
  exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_pow hπ1 j)
end GlobalTheory
