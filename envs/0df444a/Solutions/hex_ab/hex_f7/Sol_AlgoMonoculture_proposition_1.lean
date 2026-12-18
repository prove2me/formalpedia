-- Prove2me | solution 1 for AlgoMonoculture.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:50:07.370696+00:00
-- url     : https://prove2.me/submissions/79a59e28-b034-4233-a17a-b4be433c86aa

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames
import Definitions.hex_0c.hex_45.Def_AlgoMonoculture_Strategies

open AlgoMonoculture TwoPlayerGame

theorem coord_expected {A : Type*} [Fintype A] [DecidableEq A] (i : Player) (σ τ : A → ℝ) :
    (coordinationGame A).expectedPayoff i σ τ = ∑ a, σ a * τ a := by
  simp [expectedPayoff, coordinationGame, mul_ite, Finset.sum_ite_eq]

theorem div_expected {A : Type*} [Fintype A] [DecidableEq A] (i : Player) (σ τ : A → ℝ) :
    (divergenceGame A).expectedPayoff i σ τ = (∑ a, σ a) * (∑ b, τ b) - ∑ a, σ a * τ a := by
  have h : ∀ a b : A, (if a = b then (0 : ℝ) else 1) = 1 - if a = b then 1 else 0 := by
    intro a b; split_ifs <;> norm_num
  simp only [expectedPayoff, divergenceGame, h, mul_sub, mul_one, Finset.sum_sub_distrib,
    Finset.sum_mul_sum, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem uniform_mem {A : Type*} [Fintype A] (hn : 1 < Fintype.card A) :
    uniform A ∈ stdSimplex ℝ A := by
  have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 0 < Fintype.card A)
  refine ⟨fun a => ?_, ?_⟩
  · simp only [uniform]; positivity
  · simp [uniform, Finset.sum_const, Finset.card_univ]
    field_simp

theorem sum_uniform_mul {A : Type*} [Fintype A] (τ : A → ℝ) (hτ : τ ∈ stdSimplex ℝ A) :
    ∑ a, uniform A a * τ a = 1 / (Fintype.card A : ℝ) := by
  simp only [uniform, ← Finset.mul_sum, hτ.2, mul_one]

theorem solution {A : Type*} [Fintype A] [DecidableEq A] (hn : 1 < Fintype.card A) :
    (uniform A ∈ stdSimplex ℝ A ∧ IsNeutralProfile (uniform A) (uniform A)) ∧
    (∀ σ₁ ∈ stdSimplex ℝ A, ∀ σ₂ ∈ stdSimplex ℝ A, IsNeutralProfile σ₁ σ₂ →
      σ₁ = uniform A ∧ σ₂ = uniform A) ∧
    IsAnonymous (uniform A) (uniform A) ∧
    (coordinationGame A).IsMixedNash (uniform A) (uniform A) ∧
    (divergenceGame A).IsMixedNash (uniform A) (uniform A) := by
  have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 0 < Fintype.card A)
  have hU := uniform_mem hn
  have hconst : ∀ σ ∈ stdSimplex ℝ A, (∀ π : Equiv.Perm A, ∀ a, σ (π a) = σ a) →
      σ = uniform A := by
    intro σ hσ hπ
    have hc : ∀ a b, σ a = σ b := by
      intro a b
      have := hπ (Equiv.swap a b) a
      rw [Equiv.swap_apply_left] at this
      exact this.symm
    obtain ⟨a₀⟩ : Nonempty A := Fintype.card_pos_iff.1 (by omega)
    have hsum := hσ.2
    have : ∑ a, σ a = Fintype.card A * σ a₀ := by
      rw [Finset.sum_congr rfl (fun a _ => hc a a₀)]
      simp [Finset.sum_const, Finset.card_univ]
    funext a
    simp only [uniform]
    rw [hc a a₀]
    field_simp
    linarith
  refine ⟨⟨hU, fun π a => ⟨rfl, rfl⟩⟩, fun σ₁ h₁ σ₂ h₂ hN => ⟨hconst σ₁ h₁ (fun π a => (hN π a).1),
    hconst σ₂ h₂ (fun π a => (hN π a).2)⟩, rfl, ?_, ?_⟩
  · refine ⟨hU, hU, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · rw [coord_expected, coord_expected]
      have h1 := sum_uniform_mul τ hτ
      have h2 := sum_uniform_mul _ hU
      simp only [mul_comm (τ _)] at *
      rw [h1, h2]
    · rw [coord_expected, coord_expected, sum_uniform_mul τ hτ, sum_uniform_mul _ hU]
  · refine ⟨hU, hU, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · rw [div_expected, div_expected]
      have h1 := sum_uniform_mul τ hτ
      have h2 := sum_uniform_mul _ hU
      simp only [mul_comm (τ _)] at *
      rw [h1, h2, hτ.2, hU.2]
    · rw [div_expected, div_expected, sum_uniform_mul τ hτ, sum_uniform_mul _ hU, hτ.2, hU.2]
