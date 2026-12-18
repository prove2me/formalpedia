-- Prove2me | solution 1 for GaussTesting.theorem_1_4_testing_upper_bounds
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:02:12.513318+00:00
-- url     : https://prove2.me/submissions/ea559f49-2725-4beb-bbb6-fe603b43c368
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_69.hex_51.Thm_GaussTesting_theorem_4_1
import Theorems.hex_83.hex_6b.Thm_GaussTesting_theorem_5_1
import Theorems.hex_e4.hex_1a.Thm_GaussTesting_theorem_6_1
import Theorems.hex_15.hex_d2.Thm_GaussTesting_theorem_7_1
import Theorems.hex_23.hex_d1.Thm_GaussTesting_theorem_8_1
import Definitions.hex_b0.hex_7a.Def_GaussTesting_Gf
import Definitions.hex_0e.hex_65.Def_GaussTesting_Slater
import Definitions.hex_17.hex_97.Def_GaussTesting_Gb
import Definitions.hex_af.hex_7a.Def_GaussTesting_Gb0
import Definitions.hex_cd.hex_d2.Def_GaussTesting_Coh
import Definitions.hex_49.hex_e1.Def_GaussTesting_IsTester

open GaussTesting
/-- **Theorem 1.4 (Testing upper bounds).** Let `𝒞` be one of the following classes of pure states:
fermionic Gaussian states, Slater determinants, bosonic Gaussian states, zero-mean bosonic Gaussian
states, coherent states, each as a subset of the appropriate (fermionic or bosonic) Fock space. Then
there are constants `β ≥ 1` and `k ∈ {2, 3}`, dependent on the class `𝒞`, such that for any
`δ ∈ (0, 1/2)` and `0 ≤ ε₁ < ε₂ < 1` with `ε₁ < ε₂/β`, there is a `t`-copy `(ε₁, ε₂, δ)`-tester for `𝒞`,
acting on `k` copies of the state at a time, with `t = O(log(1/δ)/(ε₂ − βε₁)²)` (1.1). Only the full
class of bosonic Gaussian states requires `k = 3`; the other four testers measure `k = 2` copies at a
time.

Source: Iyer, O'Gorman, Parekh, Thompson, Zhao, *Optimal testing of fermionic and bosonic Gaussian states*, arXiv:2609.39113 (sha256 6683e57b…), Theorem 1.4, eq. (1.1), p.5.

**Formalization Note.** One conjunct per class, in the order listed, with `k = 2, 2, 3, 2, 2`. In each,
`β` and the `O`-constant `A` are chosen before the number of modes `n` and before `δ, ε₁, ε₂`
(size independence). The fermionic classes live in `ℓ²(Fin n → Fin 2)`, the bosonic ones in
`ℓ²(Fin n → ℕ)`; testers are `BlockTester`s (`k` copies per round, `t = k · rounds`) and must work for
every unit vector of the full Fock space. -/
theorem solution :
    (∃ β : ℝ, 1 ≤ β ∧ ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (δ ε₁ ε₂ : ℝ), 0 < δ → δ < 1 / 2 →
      0 ≤ ε₁ → ε₁ < ε₂ → ε₂ < 1 → ε₁ < ε₂ / β →
      ∃ T : BlockTester (FermiCap.Gaussian.Qubits n) 2, IsTester (Gf n) T ε₁ ε₂ δ ∧
        ((2 * T.rounds : ℕ) : ℝ) ≤ A * (Real.log (1 / δ) / (ε₂ - β * ε₁) ^ 2)) ∧
    (∃ β : ℝ, 1 ≤ β ∧ ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (δ ε₁ ε₂ : ℝ), 0 < δ → δ < 1 / 2 →
      0 ≤ ε₁ → ε₁ < ε₂ → ε₂ < 1 → ε₁ < ε₂ / β →
      ∃ T : BlockTester (FermiCap.Gaussian.Qubits n) 2, IsTester (Slater n) T ε₁ ε₂ δ ∧
        ((2 * T.rounds : ℕ) : ℝ) ≤ A * (Real.log (1 / δ) / (ε₂ - β * ε₁) ^ 2)) ∧
    (∃ β : ℝ, 1 ≤ β ∧ ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (δ ε₁ ε₂ : ℝ), 0 < δ → δ < 1 / 2 →
      0 ≤ ε₁ → ε₁ < ε₂ → ε₂ < 1 → ε₁ < ε₂ / β →
      ∃ T : BlockTester (Fin n → ℕ) 3, IsTester (Gb n) T ε₁ ε₂ δ ∧
        ((3 * T.rounds : ℕ) : ℝ) ≤ A * (Real.log (1 / δ) / (ε₂ - β * ε₁) ^ 2)) ∧
    (∃ β : ℝ, 1 ≤ β ∧ ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (δ ε₁ ε₂ : ℝ), 0 < δ → δ < 1 / 2 →
      0 ≤ ε₁ → ε₁ < ε₂ → ε₂ < 1 → ε₁ < ε₂ / β →
      ∃ T : BlockTester (Fin n → ℕ) 2, IsTester (Gb0 n) T ε₁ ε₂ δ ∧
        ((2 * T.rounds : ℕ) : ℝ) ≤ A * (Real.log (1 / δ) / (ε₂ - β * ε₁) ^ 2)) ∧
    (∃ β : ℝ, 1 ≤ β ∧ ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (δ ε₁ ε₂ : ℝ), 0 < δ → δ < 1 / 2 →
      0 ≤ ε₁ → ε₁ < ε₂ → ε₂ < 1 → ε₁ < ε₂ / β →
      ∃ T : BlockTester (Fin n → ℕ) 2, IsTester (Coh n) T ε₁ ε₂ δ ∧
        ((2 * T.rounds : ℕ) : ℝ) ≤ A * (Real.log (1 / δ) / (ε₂ - β * ε₁) ^ 2)) := by
  obtain ⟨A1, hA1, h1⟩ := GaussTesting.theorem_4_1
  obtain ⟨A2, hA2, h2⟩ := GaussTesting.theorem_5_1
  obtain ⟨A3, hA3, h3⟩ := GaussTesting.theorem_6_1
  obtain ⟨A4, hA4, h4⟩ := GaussTesting.theorem_7_1
  obtain ⟨A5, hA5, h5⟩ := GaussTesting.theorem_8_1
  have hs12 : (1 : ℝ) ≤ Real.sqrt 12 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs405 : (1 : ℝ) ≤ Real.sqrt (405 / 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs2 : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have conv : ∀ β ε₁ ε₂ : ℝ, 1 ≤ β → ε₁ < ε₂ / β → β * ε₁ < ε₂ := by
    intro β ε₁ ε₂ hβ h
    have hβ0 : 0 < β := by linarith
    rw [lt_div_iff₀ hβ0] at h
    linarith
  refine ⟨⟨4, by norm_num, A1, hA1, ?_⟩, ⟨Real.sqrt 12, hs12, A2, hA2, ?_⟩,
    ⟨Real.sqrt (405 / 2), hs405, A3, hA3, ?_⟩, ⟨4, by norm_num, A4, hA4, ?_⟩,
    ⟨2 * Real.sqrt 2, hs2, A5, hA5, ?_⟩⟩
  · intro n δ ε₁ ε₂ hδ hδ' h0 h12 hε2 hβ
    exact h1 n δ ε₁ ε₂ h0 h12 hε2 (conv 4 ε₁ ε₂ (by norm_num) hβ) hδ hδ'
  · intro n δ ε₁ ε₂ hδ hδ' h0 h12 hε2 hβ
    exact h2 n δ ε₁ ε₂ h0 h12 hε2 (conv _ ε₁ ε₂ hs12 hβ) hδ hδ'
  · intro n δ ε₁ ε₂ hδ hδ' h0 h12 hε2 hβ
    exact h3 n δ ε₁ ε₂ h0 h12 hε2 (conv _ ε₁ ε₂ hs405 hβ) hδ hδ'.le
  · intro n δ ε₁ ε₂ hδ hδ' h0 h12 hε2 hβ
    exact h4 n δ ε₁ ε₂ h0 h12 hε2 (conv 4 ε₁ ε₂ (by norm_num) hβ) hδ hδ'
  · intro n δ ε₁ ε₂ hδ hδ' h0 h12 hε2 hβ
    exact h5 n δ ε₁ ε₂ h0 h12 hε2 (conv _ ε₁ ε₂ hs2 hβ) hδ hδ'
