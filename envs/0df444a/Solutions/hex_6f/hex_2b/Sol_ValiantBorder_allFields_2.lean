-- Prove2me | solution 2 for ValiantBorder.allFields
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:58:29.555584+00:00
-- url     : https://prove2.me/submissions/43e539ff-4e3e-4f57-b2b0-e9328c1dfae9

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Theorems.hex_a1.hex_f2.Thm_ValiantBorder_closedLaurentLowerBound
import Theorems.hex_b1.hex_d8.Thm_ValiantBorder_laurentTransfer
import Theorems.hex_2e.hex_7f.Thm_ValiantBorder_hcInVNP

/-! A shorter deduction of Appendix N, Theorem N.5 of Claude (Anthropic),
"VP ≠ VNP over every field", from the same three platform lemmas. -/

open Statement
universe u

private theorem rate_eq {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ (1 / 1600 ^ 2 * Real.logb 2 m ^ (1 / 3 : ℝ)) =
      (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 1600 ^ 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL : 0 < Real.logb 2 m := Real.logb_pos (by norm_num) (by exact_mod_cast hm)
  symm
  apply (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos hm0 _)).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hm0,
    show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hL, Real.rpow_one]
  ring

private theorem approximate_bound : MainTheoremApprox.{u} := by
  refine ⟨1 / 1600 ^ 2, by norm_num, fun p => ?_⟩
  by_cases hp : p = 0 ∨ p.Prime
  · have closed : ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ CharP K p := by
      rcases hp with rfl | hp
      · exact ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, inferInstance⟩
      · let : Fact p.Prime := ⟨hp⟩
        exact ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance, inferInstance⟩
    obtain ⟨K, _, _, _⟩ := closed
    obtain ⟨M, hM⟩ := ValiantBorder.closedLaurentLowerBound K
    refine ⟨M + 2, fun F _ _ m hm s => ?_⟩
    have hm' : M ≤ m := by omega
    have transfer (f : MvPolynomial (Fin m × Fin m) ℤ)
        (bound : ∀ q : MvPolynomial (Fin m × Fin m) (LaurentPolynomial K), Computes q s →
          (∀ d, (∀ i : ℤ, i < 0 → (MvPolynomial.coeff d q).coeff i = 0) ∧
            (MvPolynomial.coeff d q).coeff 0 =
              MvPolynomial.coeff d (MvPolynomial.map (Int.castRingHom K) f)) →
          (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 1600 ^ 2) < s)
        (h : Approximates (MvPolynomial.map (Int.castRingHom F) f) s) :
        Beyond (1 / 1600 ^ 2) m s := by
      obtain ⟨q, hq, hcoeff⟩ := ValiantBorder.laurentTransfer (K := K) p f h
      simpa only [Beyond, rate_eq (by omega : 2 ≤ m)] using bound q hq hcoeff
    constructor
    · intro h
      exact transfer (hc ℤ m) (fun q hq hcoeff =>
        (hM m hm' s q hq).1 (by simpa [hc] using hcoeff)) (by simpa [hc] using h)
    · intro hne h
      have htwo : (2 : K) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq K p])
      exact transfer (perm ℤ m) (fun q hq hcoeff =>
        (hM m hm' s q hq).2 htwo (by simpa [perm] using hcoeff)) (by simpa [perm] using h)
  · exact ⟨0, fun F _ _ => absurd (CharP.char_is_prime_or_zero F p).symm hp⟩

theorem solution : MainTheoremApprox.{u} ∧ SeparationClosure.{u} := by
  refine ⟨approximate_bound, fun F _ inclusion => ?_⟩
  obtain ⟨c, hcpos, bounds⟩ := approximate_bound.{u}
  obtain ⟨M, hM⟩ := bounds (ringChar F)
  obtain ⟨a, ha⟩ := inclusion (ValiantBorder.hcInVNP F)
  have hexponent : Filter.Tendsto (fun m : ℕ => c * Real.logb 2 m ^ (1 / 3 : ℝ))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp
      ((Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)).const_mul_atTop hcpos
  obtain ⟨m, hm, hlarge⟩ := ((Filter.eventually_ge_atTop (M + a + 2)).and
    (hexponent.eventually_ge_atTop ((a + 1 : ℕ) : ℝ))).exists
  have hpoly : m ^ a + a ≤ m ^ (a + 1) := by
    rw [pow_succ]
    have hpow : 1 ≤ m ^ a := Nat.one_le_pow _ _ (by omega)
    have hmul := Nat.mul_le_mul_left (m ^ a) (show a + 1 ≤ m by omega)
    nlinarith
  have hle : ((m ^ a + a : ℕ) : ℝ) ≤ (m : ℝ) ^ (c * Real.logb 2 m ^ (1 / 3 : ℝ)) :=
    calc
      _ ≤ (m : ℝ) ^ ((a + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hpoly
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) hlarge
  exact (not_lt_of_ge hle) ((hM F m (by omega) _).1 (ha m).2.2)
