-- Prove2me | solution 1 for Erdos274.le_mertensProd_mul_totient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:29.522056+00:00
-- url     : https://prove2.me/submissions/9caf7d35-f908-4f64-aa07-e0d8f4573bc8

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Theorems.hex_ae.hex_aa.Thm_Erdos274_one_le_mertensProd_factor

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {s : ℕ}
    (hsQ : s.primeFactors ⊆ Q) : (s : ℚ) ≤ mertensProd Q * s.totient := by
  have hcancel : ∀ q ∈ s.primeFactors, (q : ℚ) / (q - 1) * (1 - (q : ℚ)⁻¹) = 1 := by
    intro q hq
    have h2 : (2 : ℚ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
    have hq1 : (q : ℚ) - 1 ≠ 0 := by linarith
    have hq0 : (q : ℚ) ≠ 0 := by linarith
    field_simp
  have hsplit : mertensProd Q =
      (∏ q ∈ Q \ s.primeFactors, (q : ℚ) / (q - 1)) *
        ∏ q ∈ s.primeFactors, (q : ℚ) / (q - 1) :=
    (Finset.prod_sdiff hsQ).symm
  have hrest : 1 ≤ ∏ q ∈ Q \ s.primeFactors, (q : ℚ) / (q - 1) := by
    refine Finset.prod_induction _ (fun x : ℚ ↦ 1 ≤ x)
      (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
    intro q hq
    exact one_le_mertensProd_factor (hQ q (Finset.mem_sdiff.mp hq).1)
  have hkey : mertensProd Q * s.totient =
      (∏ q ∈ Q \ s.primeFactors, (q : ℚ) / (q - 1)) * s := by
    rw [Nat.totient_eq_mul_prod_factors, hsplit]
    have hone : (∏ q ∈ s.primeFactors, (q : ℚ) / (q - 1)) *
        ∏ q ∈ s.primeFactors, (1 - (q : ℚ)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one hcancel
    calc (∏ q ∈ Q \ s.primeFactors, (q : ℚ) / (q - 1)) *
          (∏ q ∈ s.primeFactors, (q : ℚ) / (q - 1)) *
          ((s : ℚ) * ∏ q ∈ s.primeFactors, (1 - (q : ℚ)⁻¹))
        = (∏ q ∈ Q \ s.primeFactors, (q : ℚ) / (q - 1)) * s *
          ((∏ q ∈ s.primeFactors, (q : ℚ) / (q - 1)) *
            ∏ q ∈ s.primeFactors, (1 - (q : ℚ)⁻¹)) := by ring
      _ = (∏ q ∈ Q \ s.primeFactors, (q : ℚ) / (q - 1)) * s := by rw [hone, mul_one]
  rw [hkey]
  have hs0 : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  nlinarith
end Erdos274
