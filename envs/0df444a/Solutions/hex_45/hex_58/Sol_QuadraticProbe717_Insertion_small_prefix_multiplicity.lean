-- Prove2me | solution 1 for QuadraticProbe717.Insertion.small_prefix_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-13T14:21:18.81263+00:00
-- url     : https://prove2.me/submissions/12062c48-9bf0-4539-9950-0a302db2b8b1

import Definitions.hex_0a.hex_fa.Def_QuadraticProbe717_Insertion_arithmetic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open QuadraticProbe717.Insertion (maxDivisors squarePairs)

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem solution :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ) [NeZero n], n.Prime → ∀ k : ℕ, 1 < k → (k : ℝ) ≤ Real.sqrt n →
        QuadraticProbe717.Insertion.multiplicity n k ≤ maxDivisors k ∧
        (maxDivisors k : ℝ) ≤ A * (k : ℝ)^η := by
  intro η hη
  set ε := η / 2
  have hε : 0 < ε := by positivity
  set c := ε * Real.log 2
  have hc : 0 < c := mul_pos hε (Real.log_pos one_lt_two)
  set C0 : ℝ := max 1 (1 / c)
  set P0 : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hC0 : 1 ≤ C0 := le_max_left _ _
  have hC0c : 1 ≤ C0 * c := (div_le_iff₀ hc).mp (le_max_right 1 (1 / c))
  -- divisor bound: each prime power contributes at most C0, and only primes below P0 do
  have hdiv : ∀ m : ℕ, m ≠ 0 → (m.divisors.card : ℝ) ≤ C0 ^ P0 * (m : ℝ) ^ ε := by
    intro m hm
    have hfac : ∀ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < P0 then C0 else 1) * ((p : ℝ) ^ m.factorization p) ^ ε := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      set a := m.factorization p
      split_ifs with h
      · have h1 : 1 + a * c ≤ ((p : ℝ) ^ a) ^ ε :=
          calc 1 + a * c ≤ Real.exp (a * c) := by linarith [Real.add_one_le_exp (a * c)]
            _ = ((2 : ℝ) ^ a) ^ ε := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                Real.rpow_def_of_pos (by norm_num)]
              simp only [c]
              ring_nf
            _ ≤ ((p : ℝ) ^ a) ^ ε := by gcongr
        push_cast
        calc (a : ℝ) + 1 ≤ C0 * (1 + a * c) := by
              nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
          _ ≤ C0 * ((p : ℝ) ^ a) ^ ε := by gcongr
      · push Not at h
        have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε :=
          calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
                rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
            _ ≤ (p : ℝ) ^ ε := by
                gcongr
                exact (Nat.le_ceil _).trans (by exact_mod_cast h)
        calc ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast Nat.lt_two_pow_self
          _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
          _ = 1 * ((p : ℝ) ^ a) ^ ε := by
              rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul (by positivity),
                ← Real.rpow_mul (by positivity), mul_comm]
    calc (m.divisors.card : ℝ)
          = ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) := by
          rw [Nat.card_divisors hm]; push_cast; rfl
      _ ≤ ∏ p ∈ m.primeFactors, ((if p < P0 then C0 else 1) *
            ((p : ℝ) ^ m.factorization p) ^ ε) :=
          Finset.prod_le_prod (fun _ _ => by positivity) hfac
      _ = (∏ p ∈ m.primeFactors.filter (· < P0), C0) * (m : ℝ) ^ ε := by
          rw [Finset.prod_mul_distrib, Finset.prod_filter,
            Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
          congr 2
          have h := Nat.prod_factorization_pow_eq_self hm
          rw [Finsupp.prod, Nat.support_factorization] at h
          exact_mod_cast h
      _ ≤ C0 ^ P0 * (m : ℝ) ^ ε := by
          gcongr
          rw [Finset.prod_const]
          apply pow_le_pow_right₀ hC0
          calc _ ≤ (Finset.range P0).card :=
                Finset.card_le_card fun p hp => by simp at hp ⊢; exact hp.2
            _ = P0 := Finset.card_range _
  refine ⟨C0 ^ P0, by positivity, fun n _ hn k hk hkn => ⟨?_, ?_⟩⟩
  · have hk2 : k ^ 2 ≤ n := by
      have := (Real.le_sqrt (by positivity) (by positivity)).mp hkn
      exact_mod_cast this
    have lt : ∀ ab : Fin k × Fin k, ab.2.val ^ 2 - ab.1.val ^ 2 < k ^ 2 := fun ab =>
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_left ab.2.isLt two_ne_zero)
    apply Finset.sup_le
    intro r _
    rcases (squarePairs n k r).eq_empty_or_nonempty with h | ⟨⟨a0, b0⟩, h0⟩
    · simp [h]
    set N := b0.val ^ 2 - a0.val ^ 2
    -- squares below k ≤ √n differ by less than n, so the residue pins the integer difference
    have key : ∀ ab ∈ squarePairs n k r, ab.2.val ^ 2 - ab.1.val ^ 2 = N := by
      have cast : ∀ ab ∈ squarePairs n k r,
          ((ab.2.val ^ 2 - ab.1.val ^ 2 : ℕ) : ZMod n) = r := by
        intro ab h
        simp only [squarePairs, Finset.mem_filter] at h
        rw [Nat.cast_sub (Nat.pow_le_pow_left h.2.1.le 2)]
        push_cast
        exact h.2.2
      intro ab h
      have e := (cast ab h).trans (cast _ h0).symm
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((lt _).trans_le hk2),
        Nat.mod_eq_of_lt ((lt _).trans_le hk2)] at e
    have hlt : ∀ ab ∈ squarePairs n k r, ab.1.val < ab.2.val := fun ab h =>
      (Finset.mem_filter.mp h).2.1
    have hN : N ∈ Finset.Ico 1 (k ^ 2) := by
      have := Nat.pow_lt_pow_left (hlt _ h0) two_ne_zero
      simp only [Finset.mem_Ico]
      exact ⟨by simp only at this; omega, lt (a0, b0)⟩
    calc (squarePairs n k r).card ≤ N.divisors.card := by
          refine Finset.card_le_card_of_injOn (fun ab => ab.2.val - ab.1.val) ?_ ?_
          · intro ab h
            simp only [Finset.mem_coe, Nat.mem_divisors]
            refine ⟨?_, by simp only [Finset.mem_Ico] at hN; omega⟩
            rw [← key ab h, Nat.sq_sub_sq]
            exact Dvd.intro_left _ rfl
          · intro ab h ab' h' e
            simp only at e
            have k1 := key _ h
            have k2 := key _ h'
            have l1 := hlt _ h
            have l2 := hlt _ h'
            rw [Nat.sq_sub_sq] at k1 k2
            have hs : ab.2.val + ab.1.val = ab'.2.val + ab'.1.val := by
              have := k1.trans k2.symm
              rw [e] at this
              exact Nat.eq_of_mul_eq_mul_right (by omega) this
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      _ ≤ maxDivisors k := Finset.le_sup (f := fun i => i.divisors.card) hN
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup (Finset.Ico 1 (k ^ 2))
      ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, Nat.one_lt_pow two_ne_zero hk⟩⟩
      (fun i => i.divisors.card)
    simp only [Finset.mem_Ico] at hi
    unfold maxDivisors
    rw [he]
    calc (i.divisors.card : ℝ) ≤ C0 ^ P0 * (i : ℝ) ^ ε := hdiv i (by omega)
      _ ≤ C0 ^ P0 * ((k : ℝ) ^ 2) ^ ε := by
          gcongr
          exact_mod_cast hi.2.le
      _ = C0 ^ P0 * (k : ℝ) ^ η := by
          rw [show ((k : ℝ) ^ 2) = (k : ℝ) ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_mul (by positivity)]
          congr 2
          simp only [ε]
          ring
