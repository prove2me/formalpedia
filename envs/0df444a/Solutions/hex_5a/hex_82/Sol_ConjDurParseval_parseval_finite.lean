-- Prove2me | solution 1 for ConjDurParseval.parseval_finite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:33:29.714503+00:00
-- url     : https://prove2.me/submissions/dedcc89d-33b3-4d9b-86f9-767a05874471

import Definitions.hex_99.hex_b1.Def_conj_dur2_parseval
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

open ConjDurParseval ComplexConjugate

theorem solution (n : Nat) [NeZero n] (hn : 1 ≤ n) (f : ZMod n → ℂ) :
    (∑ t : ZMod n, ‖f t‖ ^ 2) =
      (∑ j : ZMod n, ‖ConjDurParseval.dft n f j.val‖ ^ 2) / n := by
  set ω := zeta n with hω
  have hn0 : n ≠ 0 := by omega
  have hprim : IsPrimitiveRoot ω n := by
    have := Complex.isPrimitiveRoot_exp n hn0
    convert this using 2
    rw [hω, zeta]; ring
  have hnorm : ‖ω‖ = 1 := hprim.norm'_eq_one hn0
  have hconj : ∀ k : ℕ, conj (ω ^ k) = (ω ^ k)⁻¹ := by
    intro k
    rw [Complex.inv_eq_conj (by rw [norm_pow, hnorm, one_pow])]
  have hsum : ∀ g : ℕ → ℂ, ∑ j : ZMod n, g j.val = ∑ i ∈ Finset.range n, g i := by
    intro g
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact Fin.sum_univ_eq_sum_range g (k+1)
  have hortho : ∀ t s : ZMod n,
      ∑ j : ZMod n, (ω ^ t.val) ^ j.val * ((ω ^ s.val) ^ j.val)⁻¹ =
        if t = s then (n : ℂ) else 0 := by
    intro t s
    have hne : ω ^ s.val ≠ 0 := pow_ne_zero _ (by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm)
    set u := ω ^ t.val * (ω ^ s.val)⁻¹ with hu
    have : ∀ j : ZMod n, (ω ^ t.val) ^ j.val * ((ω ^ s.val) ^ j.val)⁻¹ = u ^ j.val := by
      intro j; rw [hu, mul_pow, inv_pow]
    simp_rw [this]
    rw [hsum (fun i => u ^ i)]
    split_ifs with hts
    · subst hts
      have : u = 1 := by rw [hu, mul_inv_cancel₀ hne]
      simp [this]
    · have hu1 : u ≠ 1 := by
        intro h
        apply hts
        have : ω ^ t.val = ω ^ s.val := by
          rw [hu, mul_inv_eq_one₀ hne] at h; exact h
        exact ZMod.val_injective n (hprim.pow_inj (ZMod.val_lt t) (ZMod.val_lt s) this)
      have hun : u ^ n = 1 := by
        rw [hu, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm t.val, mul_comm s.val,
          pow_mul, pow_mul, hprim.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
      rw [geom_sum_eq hu1, hun, sub_self, zero_div]
  have hnsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have key : ∑ j : ZMod n, ((‖dft n f j.val‖ ^ 2 : ℝ) : ℂ) =
      (n : ℂ) * ∑ t : ZMod n, ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hnsq]
    calc ∑ j : ZMod n, dft n f j.val * conj (dft n f j.val)
        = ∑ j : ZMod n, ∑ t : ZMod n, ∑ s : ZMod n,
            f t * conj (f s) * ((ω ^ t.val) ^ j.val * ((ω ^ s.val) ^ j.val)⁻¹) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [dft, map_sum, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro t _
          apply Finset.sum_congr rfl; intro s _
          rw [map_mul, ← hω, hconj, ← pow_mul, ← pow_mul, mul_comm t.val, mul_comm s.val]
          ring
      _ = ∑ t : ZMod n, ∑ s : ZMod n, f t * conj (f s) *
            ∑ j : ZMod n, ((ω ^ t.val) ^ j.val * ((ω ^ s.val) ^ j.val)⁻¹) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro t _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum]
      _ = (n : ℂ) * ∑ t : ZMod n, f t * conj (f t) := by
          simp_rw [hortho, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro t _; ring
  have key' : ∑ j : ZMod n, ‖dft n f j.val‖ ^ 2 = (n : ℝ) * ∑ t : ZMod n, ‖f t‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast at key ⊢
    exact key
  rw [key']
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  field_simp
