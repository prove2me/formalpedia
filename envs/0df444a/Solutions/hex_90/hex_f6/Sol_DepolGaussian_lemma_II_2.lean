-- Prove2me | solution 1 for DepolGaussian.lemma_II_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T19:17:50.846941+00:00
-- url     : https://prove2.me/submissions/1b262e29-849f-4989-b619-3b8c40513ac5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Theorems.hex_c5.hex_61.Thm_DepolGaussianAux_lemma_II_2_closed
import Theorems.hex_70.hex_77.Thm_DepolGaussianAux_lemma_II_2_eta_pos
import Theorems.hex_b3.hex_f7.Thm_DepolGaussianAux_lemma_II_2_eta_zero

set_option autoImplicit false
open DepolGaussian

/-- Lemma II.2 splits into its three literal conjuncts. -/
theorem solution (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (ρ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) (hρ : IsDensity ρ) :
    let a : ℝ := (1 + η) / 2
    let b : ℝ := (1 - η) / 2
    let l1 : ℕ := (M + N) / 2
    let l2 : ℕ := (M - N) / 2
    let p : ℂ := (isoProj M N * mapTpow (depol η) M (symLift M ρ)).trace
    (p = ((multN M N : ℝ) * (a * b) ^ l2 *
        ∑ k ∈ Finset.range (N + 1), a ^ (N - k) * b ^ k : ℝ)) ∧
    (0 < η → p = ((multN M N : ℝ) / η *
        (a ^ (l1 + 1) * b ^ l2 - a ^ l2 * b ^ (l1 + 1)) : ℝ)) ∧
    (η = 0 → p = ((multN M N : ℝ) * (N + 1) / 2 ^ M : ℝ)) := by
  exact ⟨DepolGaussianAux.lemma_II_2_closed η hη0 hη1 M N hNM hpar ρ hρ,
         DepolGaussianAux.lemma_II_2_eta_pos η hη0 hη1 M N hNM hpar ρ hρ,
         DepolGaussianAux.lemma_II_2_eta_zero η hη0 hη1 M N hNM hpar ρ hρ⟩
