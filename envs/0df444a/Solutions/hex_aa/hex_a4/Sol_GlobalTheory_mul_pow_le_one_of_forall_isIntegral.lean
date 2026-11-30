-- Prove2me | solution 1 for GlobalTheory.mul_pow_le_one_of_forall_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:25:35.634464+00:00
-- url     : https://prove2.me/submissions/91e9c58d-55db-46cd-9411-c299855c0a69

import Mathlib
import Definitions.hex_ad.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeNormMulPowIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Pointwise
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K : Type} [Field K] [NumberField K]
    (I J : Submodule (𝓞 K) K) (i : ℕ) (h : ∀ y ∈ I, ∀ b ∈ J, IsIntegral ℤ (b ^ i * y)) :
    I * J ^ i ≤ 1 := by
  have mem_one : ∀ x : K, IsIntegral ℤ x → x ∈ (1 : Submodule (𝓞 K) K) := by
    intro x hx
    exact Submodule.mem_one.mpr ⟨⟨x, hx⟩, rfl⟩
  rw [Submodule.mul_le]
  intro y hy x hx
  rw [Submodule.pow_eq_span_pow_set] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := Set.mem_pow.mp hx
    apply mem_one
    rw [List.prod_ofFn]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using h y hy 0 J.zero_mem
    · apply IsIntegral.of_pow hi
      have e : (y * ∏ k, (f k : K)) ^ i = ∏ k : Fin i, ((f k : K) ^ i * y) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_pow, Finset.prod_pow, mul_comm]
      rw [e]
      exact IsIntegral.prod _ (fun k _ => h y hy _ (f k).2)
  | zero => simp
  | add x z _ _ hx hz => rw [mul_add]; exact add_mem hx hz
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
end GlobalTheory
