-- Prove2me | solution 1 for collatz_27_mod32_escaping_residual_after_three_inverse_runs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T05:15:13.033275+00:00
-- url     : https://prove2.me/submissions/33781902-4439-4faa-b261-b7c95784113c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Theorems.hex_12.hex_d4.Thm_collatz_coalescence_of_affine_certificate
import Theorems.hex_f0.hex_91.Thm_collatz_27_mod32_escaping_residual_after_three_inverse_runs_after_uniform_certificate_256

set_option autoImplicit false

theorem solution (n T : ℕ)
    (hlarge : 1358954496 ≤ n) (hclass : n % 32 = 27)
    (hmod9 : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7)
    (hpreimage : ∀ t : ℕ, t ≤ 128 → n ≤ collatzMinPreimage 16 (collatzStep^[t] n))
    (h81 : n % 81 ≠ 10)
    (h9216 : n % 9216 ≠ 1563)
    (havoid : ∀ a m : ℕ, 3 * 2 ^ (a + m) ≤ 3 ^ m →
      ¬ 3 ^ m ∣ 2 ^ a * (3 * n + 1) + 1)
    (hescape : ∀ H : ℕ, ∃ u : ℕ, ∀ t : ℕ, u ≤ t → H < collatzStep^[t] n)
    (hfloor : ∀ t e q : ℕ, 0 < q → ¬ 2 ∣ q → ¬ 3 ∣ q →
      collatzStep^[t] n = 2^e*q → 1291845632 ≤ q)
    (hT : ∀ t : ℕ, T ≤ t → n^4 < collatzStep^[t] n)
    (hsearch : ¬ (∃ t : ℕ, t < T ∧ ∃ x e h q : ℕ → ℕ,
      x 0 = collatzStep^[t] n ∧ 0 < x 3 ∧ x 3 < n ∧
      (∀ i < 3, 0 < q i ∧ 2^(e i)*x i+1 = 3^(h i)*q i ∧
         x (i+1)+1 = 2^(h i)*q i) ∧
      (∀ i < 3, 2^(e i)*x i+1 < n^((3-i)+1))))
    (hcount : ∀ s L : ℕ, 0 < L →
      let y := syracuseStep^[s+1] n
      let E := ((Finset.range L).filter fun k =>
        3^k ≤ 2^((Finset.range k).sum fun i => (3*syracuseStep^[i] y+1).factorization 2)).card
      (n-1+E)^9*(n-6) ≤ y^9*(n-6+6*((L+1)/2))) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by
  cases hc : syracuseAffineCertificate 256 (n % 2 ^ 256)
  · exact collatz_27_mod32_escaping_residual_after_three_inverse_runs_after_uniform_certificate_256 n T hlarge hclass hmod9 hpreimage h81 h9216 havoid hescape hfloor hT hsearch hcount hc
  · exact collatz_coalescence_of_affine_certificate 256 n hc
