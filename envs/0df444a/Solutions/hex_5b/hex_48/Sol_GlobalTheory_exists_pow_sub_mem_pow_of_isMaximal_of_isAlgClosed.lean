-- Prove2me | solution 1 for GlobalTheory.exists_pow_sub_mem_pow_of_isMaximal_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:08.858914+00:00
-- url     : https://prove2.me/submissions/14cd9618-0806-43d0-bfed-4ebd03430e3f

import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_88.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Theorems.hex_f8.hex_95.Thm_GlobalTheory_exists_algebraMap_sub_mem_of_isMaximal_of_isAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.EtC
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (k B : Type) [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (q : ℕ) (hq : IsUnit (q : k))
    (P : Ideal B) [hP : P.IsMaximal] (b : B) (hb : b ∉ P) :
    ∀ m : ℕ, ∃ r : B, b - r ^ q ∈ P ^ (m + 1) := by
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hq
    · exact h
  have hqB : IsUnit (q : B) := by
    have := hq.map (algebraMap k B); simpa using this
  intro m
  induction m with
  | zero =>
    obtain ⟨c, hc⟩ := exists_algebraMap_sub_mem_of_isMaximal_of_isAlgClosed k B P b
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hq0
    refine ⟨algebraMap k B z, ?_⟩
    rw [← map_pow, hz]; simpa using hc
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨e, he⟩ : ∃ e, e = b - r ^ q := ⟨_, rfl⟩
    rw [← he] at hr
    have hrP : r ∉ P := by
      intro h
      apply hb
      have h1 : r ^ q ∈ P := P.pow_mem_of_mem h q hq0
      have h2 : e ∈ P := Ideal.pow_le_self (Nat.succ_ne_zero m) hr
      have : b = e + r ^ q := by rw [he]; ring
      rw [this]; exact P.add_mem h2 h1
    have hderP : (q : B) * r ^ (q - 1) ∉ P := by
      intro h
      rcases hP.isPrime.mem_or_mem h with h | h
      · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h hqB)
      · exact hrP (hP.isPrime.mem_of_pow_mem _ h)
    obtain ⟨w, i, hi, hw⟩ := hP.exists_inv hderP
    obtain ⟨t, ht⟩ := binomExpansion (X ^ q : B[X]) r (e * w)
    simp [derivative_X_pow] at ht
    refine ⟨r + e * w, ?_⟩
    have key : b - (r + e * w) ^ q = e * i - t * w ^ 2 * e ^ 2 := by
      rw [ht]; linear_combination (-e) * hw - he
    rw [key]
    refine Ideal.sub_mem _ ?_ ?_
    · rw [pow_succ]; exact Ideal.mul_mem_mul hr hi
    · apply Ideal.mul_mem_left
      have h3 : e ^ 2 ∈ (P ^ (m + 1)) ^ 2 := Ideal.pow_mem_pow hr 2
      rw [← pow_mul] at h3
      exact Ideal.pow_le_pow_right (by omega) h3
end GlobalTheory
